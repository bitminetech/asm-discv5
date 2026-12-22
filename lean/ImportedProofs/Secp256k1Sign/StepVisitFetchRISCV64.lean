import ImportedProofs.Secp256k1Sign.StepTagFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


theorem select_fragment (l : LinkLayout) (s : CPU) (base : Word)
    {first : Option Tag} {ts : List Tag}
    (order : Ordered first ts) (pc : s.pc = base + BitVec.ofNat 64 (tagOffset first)) :
    Fragment l base s (selector (s.reg 7) ts) := by
  induction order generalizing s with
  | nil => exact .empty
  | @cons t ts _ ih =>
    have f := Fragment.atIndex (base := base) l (tagIndex t) (tagOffset (some t))
      ((tagCode t).map ordinary) (by cases t <;> rfl) ⟨fun _ => rfl,trivial⟩ pc
    obtain ⟨ip,_,tag,_⟩ := test_effect s base t pc
    unfold selector
    rw [testedTags]
    split
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using f
    next miss =>
      rw [if_neg miss] at ip
      have h := ih _ ip
      unfold selector at h
      rw [tag] at h
      rw [List.flatMap_cons]
      exact f.append h

theorem shell_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+330) :
    Fragment l base s (shellPath (s.reg 7)) := by
  have first := Fragment.atIndex (base := base) l 106 330 (shellLow.map ordinary) rfl
    ⟨fun _ => rfl,trivial⟩ pc
  obtain ⟨a,_,r,_⟩ := shell_low s base pc
  unfold shellPath
  split
  · exact first
  next low =>
    rw [if_neg low] at a
    have second := first.extend 108 336 (shellHigh.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ a
    obtain ⟨b,_⟩ := shell_high _ base a
    rw [r] at b
    split
    · exact second
    next high =>
      rw [if_neg high] at b
      exact second.extend 110 342 (shellSize.map ordinary) rfl ⟨fun _ => rfl,trivial⟩
        (by rw [run_append]; exact b)

theorem body_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+110) :
    Fragment l base s (bodyPath s.mem.read64 (s.reg 22) (s.reg 6) (s.reg 7)) := by
  obtain ⟨ip,sz,rk,status,k⟩ := select_effect s base ordered pc
  have g := Guarded.of_kept k sz status

  rw [bodyPath]
  apply (select_fragment l s base ordered pc).append
  cases pick : picked (s.reg 7) tags with
  | some t =>
    rw [pick] at ip
    have h := tagged_fragment l _ base t ip
    rw [g.memory,g.position,g.size] at h
    exact h
  | none =>
    rw [pick] at ip
    have hs := shell_fragment l _ base ip
    rw [rk] at hs
    exact hs

theorem visit_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+68)
    {b p n} (pending : Pending s.mem.read8 (s.reg 22) (s.reg 23) b p n) :
    Fragment l base s (visitPath s b p n) := by
  let u := execute (headerPath s) s
  obtain ⟨k,_,h⟩ := classify s base pc pending
  have frm : Frame s u := ⟨k.memory,k.stack,k.node,fun r hi _ => k.args r hi⟩
  have pos : u.reg 22 = s.reg 22 := frm.args 22 (by decide) (by decide)
  rw [visitPath]
  apply (header_fragment l pc).append
  cases choice : head b p n with
  | done | malformed => exact .empty
  | item len tag =>
    rw [choice] at h
    obtain ⟨ip,sz,tg⟩ := h
    have result := body_fragment l u base ip
    rw [frm.memory,pos,sz,tg] at result
    exact result

end Discv5.Step.RISCV64
