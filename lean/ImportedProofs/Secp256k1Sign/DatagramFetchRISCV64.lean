import ImportedProofs.Secp256k1Sign.DatagramBlocksRISCV64
import ImportedProofs.Secp256k1Sign.CopyLoaderRISCV64
import ImportedProofs.Discv5ReseedRISCV64.LocalSafety

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Reseed.RISCV64 (WrapperFetchPermission SamePermission)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

structure Installed (l : LinkLayout) (base : Addr) (s : CPU) : Prop where
  executable : ∀ j < (bytes l).length,
    (s.mem.perm (base + BitVec.ofNat 64 j)).x = true
  instructions : ∀ site ∈ sites l,
    let a := base + BitVec.ofNat 64 site.offset
    a.toNat % 2 = 0 ∧ WrapperFetchPermission {s with pc := a} ∧
      instructionBits s.mem a = site.encoding.fetchResult

theorem site_fetch_bytes (l : LinkLayout) :
    ∀ site ∈ sites l, site.offset + 4 ≤ (bytes l).length ∧ site.encoding.width ≤ 4 := by
  cases l <;> decide +kernel

theorem Installed.retained {l : LinkLayout} {base : Addr} {s t : CPU}
    (loaded : Installed l base s) (perm : SamePermission s t)
    (kept : ∀ j < (bytes l).length, t.mem.read8 (base + BitVec.ofNat 64 j) =
      s.mem.read8 (base + BitVec.ofNat 64 j)) :
    Installed l base t := by
  constructor
  · intro j fit
    rw [← perm]
    exact loaded.executable j fit
  intro site member
  obtain ⟨aligned, fetch, bits⟩ := loaded.instructions site member
  have bounds := site_fetch_bytes l site member
  have same : ∀ j < 4, t.mem.read8 (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) =
      s.mem.read8 (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) := by
    intro j inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept _ (by omega)
  obtain ⟨rights, eq⟩ := Discv5.IDSign.RISCV64.retained_fetch perm same fetch
  exact ⟨aligned, rights, eq.trans bits⟩

theorem Installed.active {l : LinkLayout} {base : Addr} {s t : CPU}
    (loaded : Installed l base s)
    (exec : ∀ j < (bytes l).length, (t.mem.perm (base + BitVec.ofNat 64 j)).x = true)
    (kept : ∀ j < (bytes l).length, t.mem.read8 (base + BitVec.ofNat 64 j) =
      s.mem.read8 (base + BitVec.ofNat 64 j)) :
    Installed l base t := by
  refine ⟨exec,?_⟩
  intro site member
  have bounds := site_fetch_bytes l site member
  let pc := base + BitVec.ofNat 64 site.offset
  have executable (d n : Nat) (fit : d + n ≤ 4) :
      t.mem.canExec (pc + BitVec.ofNat 64 d) n = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mpr
    intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    unfold pc
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact exec _ (by omega)
  have same (j : Nat) (inside : j < 4) :
      t.mem.read8 (pc + BitVec.ofNat 64 j) = s.mem.read8 (pc + BitVec.ofNat 64 j) := by
    unfold pc
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact kept _ (by omega)
  have first : t.mem.read16 pc = s.mem.read16 pc := by
    unfold Arm64.Memory.read16
    rw [same 0 (by decide),same 1 (by decide)]
  have word : t.mem.read32 pc = s.mem.read32 pc := by
    unfold Arm64.Memory.read32
    rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)]
  have full := executable 0 4 (by decide)
  have low := executable 0 2 (by decide)
  simp only [BitVec.add_zero] at full low
  obtain ⟨aligned,_,bits⟩ := loaded.instructions site member
  refine ⟨aligned,⟨fun _ => full,fun _ => low,fun _ _ => executable 2 2 (by decide)⟩,?_⟩
  change instructionBits t.mem pc = _
  rw [← bits]
  simp only [instructionBits,pc] at first word ⊢
  rw [first,word]

end Discv5.OnDatagram.RISCV64
