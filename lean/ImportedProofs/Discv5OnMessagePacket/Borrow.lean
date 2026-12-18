import ImportedProofs.Discv5HandleMessage.Borrow
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.ScanFrame

namespace Discv5.OnMessagePacket

open SendMessage (Layout Within)
open HandleMessage (Borrowed header_inside sender_inside)

variable {l : Layout} {d : SendMessage.Input} {q : Word}

theorem borrowed_data (v : l.Valid d) (b : Borrowed l q) : PacketData l q := by
  rcases b with (state|action|header|sender)|work
  · exact .inr (.inr state)
  · exact .inr (.inl action)
  · exact .inl ((header_inside v).2 _ header)
  · exact .inl ((sender_inside v).2 _ sender)
  · exact .inl work

theorem borrowed_stack (v : l.Valid d) (b : Borrowed l q) : ¬l.stack.Contains q := by
  intro st
  rcases borrowed_data v b with scratch|queue|state
  · exact v.stackScratch q ⟨st,scratch⟩
  · exact v.stackActions q ⟨st,queue⟩
  · exact v.stackState q ⟨st,state⟩

theorem dispatch_base (sp : Word) (n : Nat) (size : n ≤ sp.toNat)
    (aligned : sp.toNat % 16 = 0) (mul : n % 16 = 0) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have fit := sp.isLt
  have eq : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,eq]; exact size),eq]
  omega

end Discv5.OnMessagePacket
