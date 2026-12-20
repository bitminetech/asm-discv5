import ImportedProofs.Secp256k1Sign.RecordChangeLoaderRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 65000
set_option maxHeartbeats 11000000

def lowHalf (i : Nat) : BitVec 16 := image[i+1]! ++ image[i]!
def fullWord (i : Nat) : BitVec 32 :=
  ((image[i+3]! ++ image[i+2]!) ++ image[i+1]!) ++ image[i]!

def imageEncoding (i : Nat) : Encoding :=
  if isRVC (lowHalf i) then .compressed (lowHalf i) else .base (fullWord i)

theorem fetch_shape {p : Site} (member : p ∈ sites) :
    p.offset % 2 = 0 ∧ imageEncoding p.offset = p.encoding := by
  have all : sites.all (fun q => decide (q.offset % 2 = 0 ∧ imageEncoding q.offset = q.encoding)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ member)

structure Installed (base : Addr) (s : CPU) : Prop where
  fit : base.toNat + image.length ≤ 2^64
  aligned : base.toNat % 4 = 0
  bytes : ∀ i < image.length, s.mem.read8 (base + BitVec.ofNat 64 i) = image[i]!
  executable : s.mem.canExec base image.length = true

variable {base : Addr} {s : CPU}

theorem Installed.bits (h : Installed base s) {p : Site} (member : p ∈ sites) :
    instructionBits s.mem (base + BitVec.ofNat 64 p.offset) = p.encoding.fetchResult := by
  have fits := (site_fetch_bytes p member).1
  have cell (j : Nat) (small : j < 4) :
      s.mem.read8 (base + BitVec.ofNat 64 p.offset + BitVec.ofNat 64 j) = image[p.offset+j]! := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.bytes _ (by omega)
  have low : s.mem.read16 (base + BitVec.ofNat 64 p.offset) = lowHalf p.offset :=
    congrArg₂ BitVec.append (cell 1 (by decide)) (cell 0 (by decide))
  have word : s.mem.read32 (base + BitVec.ofNat 64 p.offset) = fullWord p.offset :=
    congrArg₂ BitVec.append (congrArg₂ BitVec.append
      (congrArg₂ BitVec.append (cell 3 (by decide)) (cell 2 (by decide)))
      (cell 1 (by decide))) (cell 0 (by decide))
  rw [← (fetch_shape member).2,instructionBits,low,word,imageEncoding]
  split <;> rfl

theorem Installed.code (h : Installed base s) : CallerCode base s := by
  have exec := (allPerm_true_iff _ (·.x) _ _).mp h.executable
  refine ⟨exec,?_⟩
  intro p member
  have fits := (site_fetch_bytes p member).1
  have even := (fetch_shape member).1
  have bound := h.fit
  have align := h.aligned
  have parity : (base + BitVec.ofNat 64 p.offset).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show p.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + p.offset < 2^64 by omega)]
    omega
  let a := base + BitVec.ofNat 64 p.offset
  have span (i n : Nat) (limit : i + n ≤ 4) :
      s.mem.canExec (a + BitVec.ofNat 64 i) n = true := by
    apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    unfold a
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact exec _ (by omega)
  refine ⟨parity,⟨?_,?_,?_⟩,h.bits member⟩
  · intro _
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using span 0 4 (by decide)
  · intro _
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using span 0 2 (by decide)
  · exact fun _ _ => span 2 2 (by decide)

end Discv5.RecordChange.RISCV64
