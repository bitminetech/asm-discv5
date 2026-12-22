import ImportedProofs.Secp256k1Sign.StepFragmentX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


variable {l : LinkLayout} {base : Word} {s : Cpu} {xs ys : List Instr}

theorem item_fragment (l : LinkLayout) (pc : s.rip = base+92)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    Fragment l base s (itemPath (remaining s) (sizeWord s)) := by
  have h : Matches l headerSites := header_decoded l
  have first := Fragment.atOffset (base := base) 92 remainingCode (h.slice 0 _ _ rfl)
    (by decide +kernel) pc
  obtain ⟨one,room,k⟩ := remaining_effect s base pc live target
  unfold itemPath
  split
  · exact first
  next small =>
    rw [if_neg small] at one
    have second := first.extend 109 sizeCode (h.slice 4 _ _ rfl) (by decide +kernel) one
    obtain ⟨two,len,left,j⟩ := size_effect _ base one k.live target
    rw [k.size] at two len
    rw [room] at left
    split
    · exact second
    next tiny =>
      rw [if_neg tiny] at two
      have third := second.extend 122 alignCode (h.slice 7 _ _ rfl)
        (by decide +kernel) (by rw [execute_append]; exact two)
      obtain ⟨three,sz,rem,a⟩ := alignment_effect _ base two j.live target
      rw [len] at three sz
      split
      · exact third
      next bad =>
        rw [if_neg bad] at three
        have fourth := third.extend 131 boundCode (h.slice 9 _ _ rfl)
          (by decide +kernel) (by simp only [execute_append]; exact three)
        obtain ⟨four,_,_⟩ := bound_effect _ base three a.live target
        rw [rem,left,sz] at four
        split
        · exact fourth
        next large =>
          rw [if_neg large] at four
          exact fourth.extend 140 kindCode (h.slice 11 _ _ rfl)
            (by decide +kernel) (by simp only [execute_append]; exact four)

theorem header_fragment (l : LinkLayout) (pc : s.rip = base+77)
    (live : s.ms = none) (full : canonical (base+491) = true) (fail : canonical (base+710) = true) :
    Fragment l base s (headerPath s) := by
  have first := Fragment.atOffset (l := l) (base := base) 77 gateCode (gate_decoded l)
    (by decide +kernel) pc
  let u := execute gateCode s
  obtain ⟨ip,on,mem,df,regs⟩ := gate_effect s base pc live full
  have k : Preserved (checking s) u := by
    refine ⟨on,mem,df,?_⟩
    have eq : u.regs = (checking s).regs := regs
    rw [eq]
    rfl
  have pos : position u = position s := k.position
  have stop : limit u = limit s := by
    have sp : u.regs.rsp = s.regs.rsp := by rw [k.regs]; rfl
    unfold limit
    rw [sp,k.memory]
    rfl
  have left : remaining u = remaining s := by rw [remaining,remaining,pos,stop]
  have same : sizeWord u = sizeWord s := k.size
  rw [headerPath]
  apply first.append
  split
  · exact .empty
  next more =>
    rw [if_neg (show ¬limit s ≤ s.regs.r15 from more)] at ip
    rw [← left,← same]
    exact item_fragment l ip on fail

end Discv5.Step.X86_64
