import ImportedProofs.Discv5ENRDecode.ARM64CodeSite

namespace Discv5.ENRDecode.ARM64

open Arm64

set_option maxRecDepth 25000
set_option maxHeartbeats 16000000

theorem rlpCode (base : BitVec 64) : scalarCode (Rlp.ARM64.program base).code = true := by
  change scalarCode (Rlp.ARM64.program 0).code = true
  decide +kernel

theorem keccakCode (base : BitVec 64) :
    scalarCode (Crypto.Keccak256.ARM64.program base).code = true := by
  change scalarCode (Crypto.Keccak256.ARM64.program 0).code = true
  decide +kernel

def ShortSite (start : BitVec 64) (count : Nat) (pc : BitVec 64) :=
  ∃ i : Fin count, pc = start + BitVec.ofNat 64 (4 * i.val)

theorem safeZero {pc base : BitVec 64} {m : Memory}
    (site : ShortSite base 10 pc) (loaded : Discv5.Zero.ARM64.ImageLoaded base m) :
    safeWord (m.read32 pc) = true := by
  obtain ⟨i, rfl⟩ := site
  have checked : Discv5.Zero.ARM64.words.all safeWord = true := by decide +kernel
  have bound : i.val < Discv5.Zero.ARM64.words.length := i.isLt
  rw [(loaded i).2.2, getElem!_pos Discv5.Zero.ARM64.words i.val bound]
  exact List.all_eq_true.mp checked _ (List.getElem_mem bound)

theorem safeLoadBE {pc base : BitVec 64} {m : Memory}
    (site : ShortSite base 8 pc) (loaded : Discv5.LoadBE.ARM64.ImageLoaded base m) :
    safeWord (m.read32 pc) = true := by
  obtain ⟨i, rfl⟩ := site
  have checked : Discv5.LoadBE.ARM64.words.all safeWord = true := by decide +kernel
  have bound : i.val < Discv5.LoadBE.ARM64.words.length := i.isLt
  rw [(loaded i).2.2, getElem!_pos Discv5.LoadBE.ARM64.words i.val bound]
  exact List.all_eq_true.mp checked _ (List.getElem_mem bound)

theorem safeCopy {pc base : BitVec 64} {m : Memory}
    (site : ShortSite base 12 pc) (loaded : Discv5.Copy.ARM64.ImageLoaded base m) :
    safeWord (m.read32 pc) = true := by
  obtain ⟨i, rfl⟩ := site
  have checked : Discv5.Copy.ARM64.words.all safeWord = true := by decide +kernel
  have bound : i.val < Discv5.Copy.ARM64.words.length := i.isLt
  rw [(loaded i).2.2, getElem!_pos Discv5.Copy.ARM64.words i.val bound]
  exact List.all_eq_true.mp checked _ (List.getElem_mem bound)

theorem safeRLPHeader {pc base : BitVec 64} {m : Memory}
    (site : ShortSite base 19 pc) (loaded : Discv5.RLPHeader.ARM64.ImageLoaded base m) :
    safeWord (m.read32 pc) = true := by
  obtain ⟨i, rfl⟩ := site
  have checked : Discv5.RLPHeader.ARM64.words.all safeWord = true := by decide +kernel
  have bound : i.val < Discv5.RLPHeader.ARM64.words.length := i.isLt
  rw [(loaded i).2.2, getElem!_pos Discv5.RLPHeader.ARM64.words i.val bound]
  exact List.all_eq_true.mp checked _ (List.getElem_mem bound)

end Discv5.ENRDecode.ARM64
