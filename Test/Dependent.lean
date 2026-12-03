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
