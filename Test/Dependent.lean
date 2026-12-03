import Qpf

/-!
# Dependent pairs and dependent constructor binders
-/

universe u

/-- A `Sigma`-typed argument, whose second component is functorial -/
codata SigmaTree (I : Type u) (O : I → Type u) ρ where
  | ret : ρ → SigmaTree I O ρ
  | vis : ((e : I) × (O e → SigmaTree I O ρ)) → SigmaTree I O ρ

/-- The type of `k` depends on `e` -/
codata CTree (I : Type u) (O : I → Type u) ρ where
  | ret (r : ρ)
  | tau (t : CTree I O ρ)
  | vis (e : I) (k : O e → CTree I O ρ)

/--
info: @CTree.vis : {I : Type u_1} → {O : I → Type u_1} → {ρ : Type u_1} → (e : I) → (O e → CTree I O ρ) → CTree I O ρ
-/
#guard_msgs in
  #check @CTree.vis

/-- `α`, `ε α` and the domain of `k` live in a smaller universe than `Type` itself -/
codata EventTree (ε : Type → Type) ρ where
  | ret (r : ρ)
  | tau (t : EventTree ε ρ)
  | vis {α : Type} (e : ε α) (k : α → EventTree ε ρ)

/--
info: @EventTree.vis : {ε : Type → Type} → {ρ : Type 1} → {α : Type} → ε α → (α → EventTree ε ρ) → EventTree ε ρ
-/
#guard_msgs in
  #check @EventTree.vis

example (ε : Type → Type) (e : ε Nat) : EventTree ε (ULift Nat) := .vis e (.ret ⟨·⟩)

/-- A live, non-dependent binder in between dependent ones -/
data W (A : Type) (B : A → Type) ρ where
  | sup (a : A) (r : ρ) (f : B a → W A B ρ)

/-- info: @W.sup : {A ρ : Type} → {B : A → Type} → (a : A) → ρ → (B a → W A B ρ) → W A B ρ -/
#guard_msgs in
  #check @W.sup

/-- The same dependency, with the constructor given as a type -/
codata ArrowTree (ε : Type u → Type u) ρ where
  | ret : ρ → ArrowTree ε ρ
  | vis : {α : Type u} → ε α → (α → ArrowTree ε ρ) → ArrowTree ε ρ

/--
info: @ArrowTree.vis : {ε : Type u_1 → Type u_1} →
  {ρ : Type (u_1 + 1)} → {α : Type u_1} → ε α → (α → ArrowTree ε ρ) → ArrowTree ε ρ
-/
#guard_msgs in
  #check @ArrowTree.vis

/-- Dependent functions, over an index in a smaller (`vis`) and in the same (`all`) universe -/
codata PiTree (I : Type u) (O : I → Type u) (ε : Type u → Type u) ρ where
  | ret (r : ρ)
  | vis (k : (i : I) → O i → PiTree I O ε ρ)
  | all (k : (α : Type u) → ε α → PiTree I O ε ρ)

/--
info: @PiTree.vis : {I : Type u_1} →
  {O : I → Type u_1} →
    {ε : Type u_1 → Type u_1} → {ρ : Type (u_1 + 1)} → ((i : I) → O i → PiTree I O ε ρ) → PiTree I O ε ρ
-/
#guard_msgs in
  #check @PiTree.vis

-- The `qpf` command names its instance `instMvQPFUncurried`, which `Test.Comp` also defines at the root
namespace DepQpf
qpf DepFun α := (n : Nat) → Fin n → α
qpf DepPair α := (n : Nat) × (Fin n → α)

example : DepPair Nat := ⟨2, fun i => i.val⟩
end DepQpf

/--
error: The type of a variable that a constructor argument depends on may not contain live variables:
  List ρ
-/
#guard_msgs in
codata LiveFst ρ where
  | mk (l : List ρ) (i : Fin l.length) (t : LiveFst ρ)

/-- error: No later binder depends on this implicit binder -/
#guard_msgs in
codata UnusedImplicit ρ where
  | mk {n : Nat} (r : ρ) (t : UnusedImplicit ρ)

/-!
## Recursors
An argument of the recursive type, or a function into it, gives an induction hypothesis
-/

/--
info: @W.ind : ∀ {A : Type} {B : A → Type} {ρ : Type} {motive : W A B ρ → Prop},
  (∀ (a : A) (r : ρ) (f : B a → W A B ρ), (∀ (x : B a), motive (f x)) → motive (W.sup a r f)) →
    ∀ (val : W A B ρ), motive val
-/
#guard_msgs in
  #check @W.ind

example {P : W A B ρ → Prop} (h : ∀ a r f, (∀ b, P (f b)) → P (.sup a r f)) (t : W A B ρ) : P t := by
  induction t with
  | sup a r f ih => exact h a r f ih

example (t : W A B ρ) : ∃ a r f, t = .sup a r f := by
  cases t with
  | sup a r f => exact ⟨a, r, f, rfl⟩

/-- An implicit binder, over a smaller universe, and direct recursion in- and outside of the pair -/
data FinTree (ε : Type → Type) ρ where
  | ret (r : ρ)
  | tau (t : FinTree ε ρ)
  | vis {α : Type} (e : ε α) (k : α → FinTree ε ρ) (t : FinTree ε ρ)

/--
info: @FinTree.rec : {ε : Type → Type} →
  {ρ : Type 1} →
    {motive : FinTree ε ρ → Type 1} →
      ((x : ρ) → motive (FinTree.ret x)) →
        ((x : FinTree ε ρ) → motive x → motive x.tau) →
          ({α : Type} →
              (e : ε α) →
                (k : α → FinTree ε ρ) →
                  (t : FinTree ε ρ) → ((x : α) → motive (k x)) → motive t → motive (FinTree.vis e k t)) →
            (val : FinTree ε ρ) → motive val
-/
#guard_msgs in
  #check @FinTree.rec

example {P : FinTree ε ρ → Prop} (ret : ∀ r, P (.ret r)) (tau : ∀ t, P t → P (.tau t))
    (vis : ∀ {α} (e : ε α) k t, (∀ a, P (k a)) → P t → P (.vis e k t)) (t : FinTree ε ρ) : P t := by
  induction t with
  | ret r => exact ret r
  | tau t ih => exact tau t ih
  | vis e k t ihk iht => exact vis e k t ihk iht

/-- Functions into the recursive type that are dependent, or not in a constructor with dependent binders -/
data Branch (I : Type) (O : I → Type) α where
  | leaf : α → Branch I O α
  | nat : (Nat → Branch I O α) → Branch I O α
  | dep (k : (i : I) → O i → Branch I O α)

example {P : Branch I O α → Prop} (leaf : ∀ a, P (.leaf a)) (nat : ∀ f, (∀ n, P (f n)) → P (.nat f))
    (dep : ∀ k, (∀ i o, P (k i o)) → P (.dep k)) (t : Branch I O α) : P t := by
  induction t with
  | leaf a => exact leaf a
  | nat f ih => exact nat f ih
  | dep k ih => exact dep k ih
