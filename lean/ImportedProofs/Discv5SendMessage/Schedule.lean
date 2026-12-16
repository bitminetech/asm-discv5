import ImportedProofs.Discv5SendMessage.Outcome

namespace Discv5.SendMessage

/-- A block in the linked instruction stream. A wrapper block counts
    retirements, including a branch or a direct call at its end. -/
inductive Block where
  | body (steps : Nat)
  | random
  | copy
  | find
  | storeBE
  | encode
  | send
  deriving DecidableEq

/-- Blocks are adjacent in both time and machine state. Nested events
    remain separate so that each callee's trace can be audited. -/
inductive Chain {S E : Type} (step : Block → S → E → S → Prop) :
    List Block → S → List E → S → Prop where
  | done (s) : Chain step [] s [] s
  | next {b bs s u t e es} (first : step b s e u) (rest : Chain step bs u es t) :
      Chain step (b :: bs) s (e :: es) t

variable {S E : Type} {step : Block → S → E → S → Prop}
    {s u t : S} {b : Block} {a c : List Block} {e : E} {xs ys : List E}

theorem Chain.single (h : step b s e t) : Chain step [b] s [e] t :=
  .next h (.done _)

theorem Chain.append (left : Chain step a s xs u) (right : Chain step c u ys t) :
    Chain step (a ++ c) s (xs ++ ys) t := by
  induction left with
  | done => exact right
  | next first _ ih => exact .next first (ih right)

theorem Chain.unique (det : ∀ {b s x y t u}, step b s x t → step b s y u → t = u ∧ x = y)
    (left : Chain step a s xs t) (right : Chain step a s ys u) :
    t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done => cases right; exact ⟨rfl,rfl⟩
  | next first _ ih =>
    cases right with
    | next beginPath rest =>
      obtain ⟨rfl,rfl⟩ := det first beginPath
      have p := ih rest
      exact ⟨p.1,congrArg (_ :: ·) p.2⟩

theorem Chain.length (run : Chain step a s xs t) : xs.length = a.length := by
  induction run with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

def startBlocks (isa : PacketEncode.Architecture) : List Block :=
  [.body (match isa with | .arm64 => 15 | .x86_64 => 13 | .riscv64 => 20),
   .body 4,.random,.body 4,.copy,.body 4,.find,
   .body (if isa = .x86_64 then 3 else 2)]

def sessionBlocks (isa : PacketEncode.Architecture) : List Block :=
  [.body 6,.body (if isa = .x86_64 then 3 else 4),.storeBE,.body 4,.random,
   .body (if isa = .arm64 then 4 else 5)]

def probeBlocks (isa : PacketEncode.Architecture) : List Block :=
  [.body 4,.random,.body (match isa with | .arm64 => 5 | .x86_64 => 4 | .riscv64 => 6),
   .random,.body (match isa with | .arm64 => 8 | .x86_64 => 4 | .riscv64 => 9),
   .body 4,.random,.body (if isa = .riscv64 then 4 else 3)]

def materialBlocks (isa : PacketEncode.Architecture) (i : Input) :=
  if (selected i).isSome then sessionBlocks isa else probeBlocks isa

def encoderBlocks (isa : PacketEncode.Architecture) : List Block :=
  [.body (match isa with | .arm64 => 10 | .x86_64 => 9 | .riscv64 => 13),
   .encode,.body (if isa = .x86_64 then 2 else 1)]

def queueBlocks (i : Input) : List Block :=
  if (material i).message.size ≤ 1193 then [.body 3,.send] else []

def lastBlocks (isa : PacketEncode.Architecture) : List Block :=
  [.body (match isa with | .arm64 => 8 | .x86_64 => 9 | .riscv64 => 16)]

def schedule (isa : PacketEncode.Architecture) (i : Input) :=
  startBlocks isa ++ materialBlocks isa i ++ encoderBlocks isa ++ queueBlocks i ++ lastBlocks isa

end Discv5.SendMessage
