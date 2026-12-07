import Models.Discv5SendPacketX86_64

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline

theorem checked_decoding (i : Site) :
    decode (x86Image.drop offsets[i]!) = some instructions[i]! :=
  (by decide +kernel : ∀ site : Site, decode (x86Image.drop offsets[site]!) = some instructions[site]!) i

theorem fetched {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (atPC : s.rip = sitePC base i) : fetch base s = some instructions[i]! := by
  have geometry : offsets[i]! < 110 ∧ offsets[i]! ∈ offsets :=
    (by decide +kernel : ∀ site : Site, offsets[site]! < 110 ∧ offsets[site]! ∈ offsets) i
  unfold fetch
  rw [atPC, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offsets[i]! < 2^64 by have := geometry.1; omega), if_pos geometry.2, loaded]
  exact checked_decoding i

theorem action_target (base : Address) : sitePC base 14 + 5#64 + (-162#64) = actionPC base := by
  rw [sitePC, actionPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem endpoint_copy_target (base : Address) : sitePC base 21 + 5#64 + (-6667#64) = copyPC base := by
  rw [sitePC, copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem packet_copy_target (base : Address) : sitePC base 26 + 5#64 + (-6687#64) = copyPC base := by
  rw [sitePC, copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Discv5.SendPacket.X86_64
