import ImportedProofs.Discv5OnMessagePacket.X86_64Opening

namespace Discv5.MessageDecrypt.X86_64
open X86 Crypto.Baseline Crypto.X86_64 Crypto.X86_64.Linked

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- A loaded instruction address identifies one routine. The return
    address belongs to the surrounding packet code, outside these images. -/
structure ImageLayout (image : Crypto.X86_64.Linked.Family Routine) (stop : Val) : Prop where
  separate : ∀ (s : Cpu) (a b : Routine) (i j : X86.Instr),
    FieldReplay.fetch (image.decoder a) (image.bytes a) (image.address a) s = some i →
    FieldReplay.fetch (image.decoder b) (image.bytes b) (image.address b) s = some j → a = b
  outside : ∀ (s : Cpu) (a : Routine) (i : X86.Instr),
    FieldReplay.fetch (image.decoder a) (image.bytes a) (image.address a) s = some i → s.rip ≠ stop

variable {image : Crypto.X86_64.Linked.Family Routine} {stop : Val} {authority : Authority}
  {s t u : Cpu} {xs ys : List Event}

theorem returned_unique (layout : ImageLayout image stop)
    (left : LinkedReplay image authority s xs t) (right : LinkedReplay image authority s ys u)
    (one : t.rip = stop) (two : u.rip = stop) : t = u ∧ xs = ys := by
  induction left generalizing ys u with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | step live fetched form observed grants rest => exact (layout.outside _ _ _ fetched one).elim
  | step live fetched form observed grants rest ih =>
    cases right with
    | nil => exact (layout.outside _ _ _ fetched two).elim
    | step live' fetched' form' observed' grants' rest' =>
      cases layout.separate _ _ _ _ _ fetched fetched'
      cases Option.some.inj (fetched.symm.trans fetched')
      cases Option.some.inj (observed.symm.trans observed')
      obtain ⟨rfl,rfl⟩ := ih rest' one two
      exact ⟨rfl,rfl⟩

end Discv5.MessageDecrypt.X86_64
