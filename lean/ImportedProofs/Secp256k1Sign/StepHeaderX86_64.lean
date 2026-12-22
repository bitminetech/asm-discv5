import ImportedProofs.Secp256k1Sign.StepBoundsX86_64
import ImportedProofs.Secp256k1Sign.StepPending

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def itemPath (room size : Word) : List Instr :=
  if room < 16 then remainingCode
  else if size < 16 then remainingCode ++ sizeCode
  else if size &&& 7 ≠ 0 then remainingCode ++ sizeCode ++ alignCode
  else if room < size then remainingCode ++ sizeCode ++ alignCode ++ boundCode
  else remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode



theorem item_prefix (room size : Word) :
    (remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode).take
      (itemPath room size).length = itemPath room size := by unfold itemPath; split_ifs <;> rfl

def classified (base : Word) (t : Cpu) : Head → Prop
  | .done => t.rip = base+491
  | .malformed => t.rip = base+710
  | .item size kind => t.rip = base+144 ∧ t.regs.rdx = size ∧ t.regs.rcx = kind

theorem item_effect (s : Cpu) (base : Word) (pc : s.rip = base+92)
    (live : s.ms = none) (target : canonical (base+710) = true) (more : ¬limit s ≤ position s) :
    let t := execute (itemPath (remaining s) (sizeWord s)) s
    Preserved s t ∧ classified base t (inspect (s.mem.readSize .q) (position s) (limit s)) := by
  obtain ⟨one,room,k⟩ := remaining_effect s base pc live target
  unfold inspect
  rw [if_neg more]
  change (let t := execute (itemPath (remaining s) (sizeWord s)) s
          Preserved s t ∧ classified base t
            (if remaining s < 16 then .malformed else if sizeWord s < 16 then .malformed
             else if sizeWord s &&& 7 ≠ 0 then .malformed
             else if remaining s < sizeWord s then .malformed else .item (sizeWord s) (kindWord s)))
  unfold itemPath
  by_cases small : remaining s < 16
  · rw [if_pos small,if_pos small]
    rw [if_pos small] at one
    exact ⟨k,one⟩
  rw [if_neg small,if_neg small]
  rw [if_neg small] at one
  obtain ⟨two,len,left,j⟩ := size_effect _ base one k.live target
  rw [k.size] at two len
  rw [room] at left
  by_cases tiny : sizeWord s < 16
  · rw [if_pos tiny,if_pos tiny,execute_append]
    rw [if_pos tiny] at two
    exact ⟨k.trans j,two⟩
  rw [if_neg tiny,if_neg tiny]
  rw [if_neg tiny] at two
  obtain ⟨three,sz,rem,a⟩ := alignment_effect _ base two j.live target
  rw [len] at three sz
  have pre := (k.trans j).trans a
  by_cases bad : sizeWord s &&& 7 ≠ 0
  · rw [if_pos bad,if_pos bad,execute_append,execute_append]
    rw [if_pos bad] at three
    exact ⟨pre,three⟩
  rw [if_neg bad,if_neg bad]
  rw [if_neg bad] at three
  obtain ⟨four,length,b⟩ := bound_effect _ base three a.live target
  rw [rem,left,sz] at four
  have safe := pre.trans b
  by_cases large : remaining s < sizeWord s
  · rw [if_pos large,if_pos large,execute_append,execute_append,execute_append]
    rw [if_pos large] at four
    exact ⟨safe,four⟩
  rw [if_neg large,if_neg large,execute_append,execute_append,execute_append,execute_append]
  rw [if_neg large] at four
  obtain ⟨five,kind,actual,c⟩ := kind_effect _ base four b.live
  exact ⟨safe.trans c,five,actual.trans (length.trans sz),kind.trans safe.kind⟩


end Discv5.Step.X86_64
