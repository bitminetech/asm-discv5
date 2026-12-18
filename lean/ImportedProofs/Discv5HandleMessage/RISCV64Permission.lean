import ImportedProofs.Discv5HandleMessage.RISCV64Visibility

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 560000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open SendMessage (Every Covers)
open Discv5.LogDistance.RISCV64 (granulesAt)
variable {initial : Machine}

/-- The entire directly addressed stack extent, including both x86 return slots. -/
def localStack (initial : Machine) : Crypto.Baseline.Region := ⟨(stack initial).base,112⟩

def localByte (l : Layout) (initial : Machine) (q : Address) :=
  (localStack initial).Contains q ∨ l.scratch.Contains q

def Operand (l : Layout) (initial : Machine) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l initial (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l initial op) :
    Covers (localByte l initial) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (initial : Machine) (code : Address → Prop)
    (e : Access) : Prop where
  fetch : ∀ g ∈ e.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)
  read : Operand l initial e.read
  write : Operand l initial e.write

theorem authorize (entry : SaveEntry p initial base) (k : SiteIndex) {e : Access}
    (fetch : e.granules = granulesAt (sitePC base k) (siteAt k).encoding)
    (reads : Operand l initial e.read) (writes : Operand l initial e.write) :
    Authorized l initial (callerCode base).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro g member n fit
  rw [fetch] at member
  have same : Discv5.LoadBE.RISCV64.granulesAt (sitePC base k) (sharedSite (siteAt k)).encoding =
      granulesAt (sitePC base k) (siteAt k).encoding := by
    cases enc : (siteAt k).encoding <;> simp [sharedSite,sharedEncoding,enc,
      Discv5.LoadBE.RISCV64.granulesAt,granulesAt]
  rw [← same] at member
  by_cases fixed : k.val ≠ 44
  · exact covered_granules entry.callerValid entry.alignment (site_geometry .runner k fixed) member n fit
  · have key : k = 44 := Fin.ext (by simpa using fixed)
    subst k
    exact covered_granules entry.callerValid entry.alignment (decoder_geometry .runner) member n fit

abbrev Allowed (l : Layout) (base : Address) (initial : Machine) :=
  Authorized l initial (callerCode base).Contains

theorem frame_access (valid : (localStack initial).Valid) (off w : Nat)
    (fit : off+w ≤ (localStack initial).bytes) :
    Operand l initial (some ((localStack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ (by omega)

theorem frame_zero (valid : (localStack initial).Valid) :
    Operand l initial (some ((stack initial).base,8)) := by
  have h := frame_access (l := l) valid 0 8 (by change _ ≤ 112; decide)
  rw [BitVec.add_zero] at h
  exact h

end Discv5.HandleMessage.RISCV64
