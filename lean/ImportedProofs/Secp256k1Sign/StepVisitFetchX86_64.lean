import ImportedProofs.Secp256k1Sign.StepTagFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


theorem select_fragment (l : LinkLayout) (s : Cpu) (base : Word) (live : s.ms = none)
    (safe : Destinations base) {first : Option Tag} {ts : List Tag}
    (order : Ordered first ts) (pc : s.rip = base + BitVec.ofNat 64 (tagOffset first)) :
    Fragment l base s (selector s.regs.rcx ts) := by
  induction order generalizing s with
  | nil => exact .empty
  | @cons t ts _ ih =>
    have hit : Matches l (located (tagOffset (some t)) (tagCode t)) := by
      have sites := tag_decoded l t
      simp only [tagCode,List.map_cons,List.map_nil,List.cons.injEq] at sites
      intro p mem
      simp only [located,tagCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact sites.1
      · exact sites.2.1
    have f := Fragment.atOffset (base := base) _ _ hit (by cases t <;> decide +kernel) pc
    obtain ⟨ip,regs,on,_⟩ := test_effect s base t pc live safe
    unfold selector
    rw [testedTags]
    split
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using f
    next miss =>
      rw [if_neg miss] at ip
      have h := ih _ on ip
      unfold selector at h
      rw [regs] at h
      rw [List.flatMap_cons]
      exact f.append h

theorem shell_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+448)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    Fragment l base s (shellPath s.regs.rcx) := by
  have m : Matches l lengthSites := lengths_decoded l
  have first := Fragment.atOffset (base := base) 448 shellLow (m.slice 14 _ _ rfl) (by decide +kernel) pc
  obtain ⟨a,r,d,_⟩ := shell_low s base pc live target
  unfold shellPath
  split
  · exact first
  next low =>
    rw [if_neg low] at a
    have second := first.extend 458 shellHigh (m.slice 16 _ _ rfl) (by decide +kernel) a
    obtain ⟨b,_⟩ := shell_high _ base a d target
    rw [r] at b
    split
    · exact second
    next high =>
      rw [if_neg high] at b
      exact second.extend 468 shellSize (m.slice 18 _ _ rfl) (by decide +kernel)
        (by rw [execute_append]; exact b)

theorem body_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+144)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) (safe : Destinations base) :
    Fragment l base s (bodyPath (s.mem.readSize .q) (position s) s.regs.rdx s.regs.rcx) := by
  obtain ⟨ip,r,on,df,m⟩ := select_effect s base live safe ordered pc
  have g := Guarded.of_regs on df m r
  have rk : (execute (selector (s.regs.rcx) tags) s).regs.rcx = s.regs.rcx := by
    rw [r]
  rw [bodyPath]
  apply (select_fragment l s base live safe ordered pc).append
  cases pick : picked s.regs.rcx tags with
  | some t =>
    rw [pick] at ip
    have h := tagged_fragment l _ base t ip on bad ok port
    rw [g.memory,g.position,g.size] at h
    exact h
  | none =>
    rw [pick] at ip
    have h := shell_fragment l _ base ip on bad
    rw [rk] at h
    exact h

theorem visit_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+77)
    {b p n} (pending : Pending s.mem.read (position s) (limit s) b p n)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true)
    (safe : Destinations base) (full : canonical (base+491) = true) :
    Fragment l base s (visitPath s b p n) := by
  let u := execute (headerPath s) s
  obtain ⟨k,h⟩ := classify s base pc live full bad pending
  have frm : Frame s u := by
    refine ⟨k.live,k.direction,k.memory,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [k.regs] <;> rfl
  have pos : position u = position s := frm.cursor
  rw [visitPath]
  apply (header_fragment l pc live full bad).append
  cases choice : head b p n with
  | done | malformed => exact .empty
  | item len tag =>
    rw [choice] at h
    obtain ⟨ip,sz,tg⟩ := h
    have result := body_fragment l u base ip frm.live bad ok port safe
    rw [frm.memory,pos,sz,tg] at result
    exact result

end Discv5.Step.X86_64
