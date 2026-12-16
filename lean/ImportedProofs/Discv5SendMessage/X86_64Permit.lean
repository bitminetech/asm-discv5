import ImportedProofs.Discv5SendMessage.X86_64Start
import ImportedProofs.Discv5SendMessage.DrawScope

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.Random.X86_64
variable {d : DrawSite}

open Crypto.X86_64 (imageRegion)
open Crypto.Baseline (Authority)
open Discv5.Reseed.X86_64 (privateStack originalReturn)

structure DrawPlatform (base sha : Address) (disp : UInt32) (g : Authority)
    (l : Layout) (code : Address → Prop) (s : Cpu) : Prop where
  linked : DirectCall base sha disp
  loaded : Loaded base disp s.mem
  shaLoaded : Crypto.X86_64.ImageLoaded sha s.mem
  programValid : (Random.X86_64.program base).Valid
  shaValid : (imageRegion sha).Valid
  image : ∀ q, (Random.X86_64.program base).Contains q ∨ (imageRegion sha).Contains q → code q
  canonical : ∀ q, (SendMessage.scope l code).protected q → X86.canonical q = true
  read : ∀ q, (SendMessage.scope l code).protected q → g.readable q
  write : ∀ q, privateArea l q → g.writable q
  exec : ∀ q, (Random.X86_64.program base).Contains q ∨ (imageRegion sha).Contains q → g.executable q

theorem return_area (v : l.Valid i) (a : l.isa = .x86_64)
    (ptr : s.regs.get .rsp = l.childSP) :
    Within (originalReturn s) l.stack ∧ (privateStack s).Disjoint (originalReturn s) := by
  have fits : 664 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have low := child_lower v fits
  have upper : l.childSP.toNat + 8 ≤ 2^64 := by
    have h := (Layout.frame_valid v).upper
    simp only [Layout.frame,PacketEncode.Frame.linkSize,a] at h
    exact h
  unfold originalReturn privateStack
  rw [ptr]
  have bottom : (l.childSP-664#64).toNat = l.childSP.toNat-664 := BitVec.toNat_sub_of_le low
  refine ⟨⟨upper,?_⟩,?_⟩
  · intro q h
    apply (Layout.frame_stack v).2
    have lo : l.frame.stack.base.toNat + l.frame.depth = l.childSP.toNat :=
      (Layout.frame_valid v).low_address
    have size : l.frame.stack.bytes = l.frame.depth + 8 := by
      change l.frame.depth+l.linkBytes = _
      rw [Layout.linkBytes,a]
      rfl
    unfold Crypto.Baseline.Region.Contains at *
    dsimp only at h
    omega
  · intro q h
    simp only [Crypto.Baseline.Region.Contains] at h
    omega

theorem draw_entry {base sha disp g}
    (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (pc : s.rip = base) (live : s.ms = none) (forward : s.flags.df = false)
    (state : s.regs.get .rdi = l.state) (ptr : s.regs.get .rsp = l.childSP)
    (dest : output s = d.region l) (ret : canonical (continuation s) = true)
    (platform : DrawPlatform base sha disp g l code s) :
    Random.X86_64.Entry base sha disp s g ∧
      PacketEncode.Delegation (SendMessage.scope l code) (Random.X86_64.scope base sha s) := by
  have fits : 664 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have stack : Within (privateStack s) l.stack := by
    unfold privateStack
    rw [ptr]
    exact Layout.child_stack v fits
  have area := draw_areas v d stack
  obtain ⟨link,free⟩ := return_area v a ptr
  have key : keyState s = l.seed := by unfold keyState; rw [state]; rfl
  have counter : countState s = l.cursor := by unfold countState; rw [state]; rfl
  have text : ∀ q, (Random.X86_64.scope base sha s).shared q →
      code q ∨ l.seed.Contains q ∨ (l.stack.Contains q ∧ ¬drawWrite l d (privateStack s) q) := by
    rintro q (self|sha|ret|seed)
    · exact .inl (platform.image q (.inl self))
    · exact .inl (platform.image q (.inr sha))
    · refine .inr (.inr ⟨link.2 q ret,?_⟩)
      rintro (st|count|out)
      · exact free q ⟨st,ret⟩
      · exact v.stackState q ⟨link.2 q ret,area.counter.2 q count⟩
      · exact v.stackScratch q ⟨link.2 q ret,area.output.2 q out⟩
    · rw [key] at seed
      exact .inr (.inl seed)
  have writes : ∀ q, (Random.X86_64.scope base sha s).exclusive q →
      drawWrite l d (privateStack s) q := by
    intro q h
    change (privateStack s).Contains q ∨ (countState s).Contains q ∨ (output s).Contains q at h
    rw [counter,dest] at h
    exact h
  obtain ⟨loan,separate⟩ := draw_loan area sep writes text
  refine ⟨⟨live,pc,platform.linked,platform.loaded,platform.shaLoaded,forward,?_,?_,link.1,
    platform.programValid,platform.shaValid,?_,?_,?_,separate,?_,?_,?_,
    fun q h => platform.canonical q (loan.read q h),ret,?_,
    fun q h => platform.write q (loan.write q h),platform.exec⟩,loan⟩
  · rw [ptr]
    exact child_lower v fits
  · rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  · rw [key]
    exact area.key.1
  · rw [counter]
    exact area.counter.1
  · rw [dest]
    exact area.output.1
  · rw [counter,dest]
    exact area.counterOutput
  · rw [counter]
    exact area.stackCounter
  · rw [dest]
    exact area.stackOutput
  · rintro q (h|st|count)
    · exact platform.read q (loan.read q (.inl h))
    · exact platform.read q (loan.read q (.inr (.inl st)))
    · exact platform.read q (loan.read q (.inr (.inr (.inl count))))

end Discv5.SendMessage.X86_64
