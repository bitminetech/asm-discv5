import ImportedProofs.Discv5OnMessagePacket.ARM64Opening

namespace Discv5.MessageDecrypt.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- A loaded instruction address identifies one routine. The return
    address belongs to the surrounding packet code, outside these images. -/
structure ImageLayout (image : Routine → Program) (stop : BitVec 64) : Prop where
  separate : ∀ (s : State) (a b : Routine) (i j : Arm64.Instr),
    (image a).fetch s.pc = some i →
    (image b).fetch s.pc = some j → a = b
  outside : ∀ (s : State) (a : Routine) (i : Arm64.Instr),
    (image a).fetch s.pc = some i → s.pc ≠ stop

variable {image : Routine → Program} {stop : BitVec 64}
  {s t u : State} {xs ys : List InstructionObservation}

theorem returned_unique (layout : ImageLayout image stop)
    (left : LinkedExecution image s xs t) (right : LinkedExecution image s ys u)
    (one : t.pc = stop) (two : u.pc = stop) : t = u ∧ xs = ys := by
  induction left generalizing ys u with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | step allowed live fetched mem rest => exact (layout.outside _ _ _ fetched one).elim
  | step allowed live fetched mem rest ih =>
    cases right with
    | nil => exact (layout.outside _ _ _ fetched two).elim
    | step allowed' live' fetched' mem' rest' =>
      cases layout.separate _ _ _ _ _ fetched fetched'
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl,rfl⟩ := ih rest' one two
      exact ⟨rfl,rfl⟩

end Discv5.MessageDecrypt.ARM64
