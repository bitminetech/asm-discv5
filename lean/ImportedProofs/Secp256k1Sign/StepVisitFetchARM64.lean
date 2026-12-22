import ImportedProofs.Secp256k1Sign.StepTagFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


theorem selector_fragment (l : LinkLayout) (s : State) (base : Word) {first : Option Tag} {ts : List Tag}
    (order : Ordered first ts) (pc : s.pc = base + BitVec.ofNat 64 (tagOffset first)) :
    Fragment l base s (selector (s.readReg64 .x11) ts) := by
  induction order generalizing s with
  | nil => exact .empty
  | @cons t ts _ ih =>
    have test : Fragment l base s (tagCode t) :=
      .atIndex l (tagOffset (some t) / 4) _ (tag_decoded l t)
        (by cases t <;> decide +kernel) (by cases t <;> exact pc)
    unfold selector
    rw [testedTags]
    split
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using test
    next diff =>
      obtain ⟨ip,regs,_⟩ := test_effect s base t pc
      rw [if_neg diff] at ip
      have rest := ih _ ip
      have tag : (runDecoded (tagCode t) s).readReg64 .x11 = s.readReg64 .x11 := by
        change (runDecoded (tagCode t) s).regs.read _ = s.regs.read _
        rw [regs]
      rw [tag] at rest
      exact test.append rest

theorem shell_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+420) :
    Fragment l base s (shellPath (s.readReg64 .x11)) := by
  have test := Fragment.atIndex (base := base) l 105 shellLow rfl (by decide +kernel) pc
  rw [shellPath]
  split
  · exact test
  next low =>
    obtain ⟨first,r,_⟩ := shell_low s base pc
    rw [if_neg low] at first
    have high := test.extend 107 shellHigh rfl (by decide +kernel) first
    split
    · exact high
    next small =>
      have tag : (runDecoded shellLow s).readReg64 .x11 = s.readReg64 .x11 := by
        simp only [State.readReg64,r]
      have last := (shell_high _ base first).1
      rw [tag,if_neg small] at last
      exact high.extend 109 shellSize rfl (by decide +kernel) (by rw [run_append]; exact last)

theorem body_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+144)
    (read : ∀ j : Nat, j+8 ≤ (s.readReg64 .x10).toNat → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Fragment l base s (bodyPath s.mem.read64 (position s) (s.readReg64 .x10) (s.readReg64 .x11)) := by
  obtain ⟨ip,r,sp,status,m⟩ := select_effect s base ordered pc
  rw [bodyPath]
  apply (selector_fragment l s base ordered pc).append
  cases pick : picked (s.readReg64 .x11) tags with
  | some t =>
    rw [pick] at ip
    have g := Guarded.of_regs status sp m r
    have h := tagged_fragment l _ base t ip (by rw [g.size,g.memory,g.position]; exact read)
    rw [g.memory,g.position,g.size] at h
    exact h
  | none =>
    rw [pick] at ip
    have h := shell_fragment l _ base ip
    have tag : (runDecoded (selector (s.readReg64 .x11) tags) s).readReg64 .x11 = s.readReg64 .x11 :=
      congrArg (fun regs => regs.read 11) r
    rw [tag] at h
    exact h

theorem visit_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+88)
    {b p n} (pending : Pending s.mem.read8 (position s) (limit s) b p n)
    (read : ∀ j : Nat, j+8 ≤ n → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Fragment l base s (visitPath s b p n) := by
  rw [visitPath]
  apply (header_fragment l pc pending read).append
  cases choice : head b p n with
  | done | malformed => exact .empty
  | item len tag =>
    obtain ⟨k,h⟩ := classify s base pc pending read
    rw [choice] at h
    obtain ⟨ip,sz,tg⟩ := h
    have x := pending.item (word_view s.mem _ _) ((pending.inspect (word_view s.mem _ _)).trans choice)
    have pos : position (runDecoded (headerPath s) s) = position s := k.position
    have mem : (runDecoded (headerPath s) s).mem = s.mem := k.memory
    have result := body_fragment l _ base ip (by
      intro j room aligned
      rw [sz] at room
      rw [mem,pos]
      exact read _ (room.trans x.fits) aligned)
    rw [mem,pos,sz,tg] at result
    exact result

end Discv5.Step.ARM64
