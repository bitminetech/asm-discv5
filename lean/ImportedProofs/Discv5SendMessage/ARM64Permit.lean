import ImportedProofs.Discv5SendMessage.ARM64Start
import ImportedProofs.Discv5SendMessage.DrawScope

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.Random.ARM64
variable {d : DrawSite}

open Crypto.ARM64.Imported (callerImage)

structure DrawPlatform (base sha copy : Address) (calls : BranchWords)
    (l : Layout) (code : Address → Prop) (s : State) : Prop where
  ownValid : (wrapperImage base).Valid
  shaValid : (callerImage sha).Valid
  copyValid : (copyImage copy).Valid
  image : ∀ q, (wrapperImage base).Contains q ∨ (callerImage sha).Contains q ∨
    (copyImage copy).Contains q → code q
  wrapperCopy : (wrapperImage base).Disjoint (copyImage copy)
  read : ∀ q, privateArea l q → s.mem.canRead q 1 = true
  write : ∀ q, privateArea l q → s.mem.canWrite q 1 = true
  ownLoaded : (Random.ARM64.program base calls).CodeLoaded s.mem
  shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  relocated : Relocations base sha copy calls

theorem draw_entry {base sha copy calls}
    (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (pc : s.pc = base) (live : s.status = .Running)
    (state : s.readReg64 .x0 = l.state) (ptr : s.sp = l.childSP)
    (dest : callerOutputRegion s = d.region l)
    (platform : DrawPlatform base sha copy calls l code s) :
    Random.ARM64.Entry base sha copy calls s ∧
      PacketEncode.Delegation (SendMessage.scope l code) (Random.ARM64.scope base sha copy s) := by
  have fits : 608 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have stack : Within (callerStackRegion s) l.stack := by
    unfold callerStackRegion
    rw [ptr]
    exact Layout.child_stack v fits
  have area := draw_areas v d stack
  have key : callerKeyRegion s = l.seed := by unfold callerKeyRegion; rw [state]; rfl
  have counter : callerCounterRegion s = l.cursor := by unfold callerCounterRegion; rw [state]; rfl
  have text : ∀ q, (Random.ARM64.scope base sha copy s).shared q →
      code q ∨ l.seed.Contains q ∨ (l.stack.Contains q ∧ ¬drawWrite l d (callerStackRegion s) q) := by
    rintro q (seed|image)
    · rw [key] at seed
      exact .inr (.inl seed)
    · exact .inl (platform.image q image)
  have writes : ∀ q, (Random.ARM64.scope base sha copy s).exclusive q →
      drawWrite l d (callerStackRegion s) q := by
    intro q h
    change (callerStackRegion s).Contains q ∨ (callerCounterRegion s).Contains q ∨
      (callerOutputRegion s).Contains q at h
    rw [counter,dest] at h
    exact h
  obtain ⟨loan,separate⟩ := draw_loan area sep writes text
  refine ⟨⟨pc,live,?_,ptr.symm ▸ child_lower v fits,?_,dest.symm ▸ area.output.1,
    platform.ownValid,platform.shaValid,platform.copyValid,separate,
    counter.symm ▸ area.stackCounter,dest.symm ▸ area.stackOutput,?_,platform.wrapperCopy,
    ?_,?_,?_,?_,?_,?_,platform.ownLoaded,platform.shaLoaded,platform.copyLoaded,platform.relocated⟩,loan⟩
  · rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  · have size : l.state.toNat + 245392 ≤ 2^64 := v.state.1
    change (s.readReg64 .x0).toNat + 152 ≤ 2^64
    rw [state]
    omega
  · rw [counter,dest]
    exact area.counterOutput
  · rw [key]
    exact fun q h => platform.read q (.inr (.inl (area.key.2 q h)))
  · rw [counter]
    exact fun q h => platform.read q (.inr (.inl (area.counter.2 q h)))
  · exact fun q h => platform.write q (loan.write q (.inr (.inl h)))
  · exact fun q h => platform.read q (.inl (area.stack.2 q h))
  · exact fun q h => platform.write q (loan.write q (.inl h))
  · exact fun q h => platform.write q (loan.write q (.inr (.inr h)))

end Discv5.SendMessage.ARM64
