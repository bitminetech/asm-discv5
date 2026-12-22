import ImportedProofs.Secp256k1Sign.StepRemainingRISCV64
import ImportedProofs.Secp256k1Sign.StepPending

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

theorem run_append (xs ys : List Operation) (s : CPU) :
    execute (xs ++ ys) s = execute ys (execute xs s) := by
  simp only [execute,List.foldl_append]

theorem Kept.position {s t : CPU} (h : Kept s t) : t.reg 22 = s.reg 22 :=
  h.args 22 (by decide)

theorem Kept.size {s t : CPU} (h : Kept s t) : sizeWord t = sizeWord s := by
  rw [sizeWord,sizeWord,h.position,h.memory]

theorem Kept.kind {s t : CPU} (h : Kept s t) : kindWord t = kindWord s := by
  rw [kindWord,kindWord,h.position,h.memory]

def itemPath (room size : Word) : List Operation :=
  if room < 16 then remainingCode
  else if size < 16 then remainingCode ++ sizeCode
  else if size &&& 7 ≠ 0 then remainingCode ++ sizeCode ++ alignCode
  else if room < size then remainingCode ++ sizeCode ++ alignCode ++ boundCode
  else remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode


theorem item_prefix (l : LinkLayout) (room size : Word) :
    (((sites l).drop 30).take (itemPath room size).length).map
      (fun i => aesInstruction (i.encoding.width,i.instr)) = (itemPath room size).map some := by
  have full := header_decoded l
  have len : (itemPath room size).length ≤ 10 := by unfold itemPath; split_ifs <;> decide
  have kept : (remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode).take
      (itemPath room size).length = itemPath room size := by unfold itemPath; split_ifs <;> rfl
  have h := congrArg (List.take (itemPath room size).length) full
  rwa [← List.map_take,← List.map_take,List.take_take,Nat.min_eq_left len,kept] at h

def classified (base : Word) (t : CPU) : Head → Prop
  | .done => t.pc = base+358
  | .malformed => t.pc = base+530
  | .item size kind => t.pc = base+110 ∧ t.reg 6 = size ∧ t.reg 7 = kind

theorem item_effect (s : CPU) (base : Word) (pc : s.pc = base+74)
    (more : ¬s.reg 23 ≤ s.reg 22) :
    let t := execute (itemPath (remaining s) (sizeWord s)) s
    Kept s t ∧ t.reg 10 = s.reg 10 ∧ classified base t (inspect s.mem.read64 (s.reg 22) (s.reg 23)) := by
  obtain ⟨one,room,x,k⟩ := remaining_effect s base pc
  unfold inspect
  rw [if_neg more]
  change (let t := execute (itemPath (remaining s) (sizeWord s)) s
          Kept s t ∧ t.reg 10 = s.reg 10 ∧ classified base t
            (if remaining s < 16 then .malformed else if sizeWord s < 16 then .malformed
             else if sizeWord s &&& 7 ≠ 0 then .malformed
             else if remaining s < sizeWord s then .malformed else .item (sizeWord s) (kindWord s)))
  unfold itemPath
  by_cases small : remaining s < 16
  · rw [if_pos small,if_pos small]
    rw [if_pos small] at one
    exact ⟨k,x,one⟩
  rw [if_neg small,if_neg small]
  rw [if_neg small] at one
  obtain ⟨two,len,left,y,j⟩ := size_effect _ base one
  rw [k.size] at two len
  rw [room] at left
  by_cases tiny : sizeWord s < 16
  · rw [if_pos tiny,if_pos tiny,run_append]
    rw [if_pos tiny] at two
    exact ⟨k.trans j,y.trans x,two⟩
  rw [if_neg tiny,if_neg tiny]
  rw [if_neg tiny] at two
  obtain ⟨three,sz,rem,z,a⟩ := alignment_effect _ base two
  rw [len] at three sz
  have pre := (k.trans j).trans a
  have err := z.trans (y.trans x)
  by_cases bad : sizeWord s &&& 7 ≠ 0
  · rw [if_pos bad,if_pos bad,run_append,run_append]
    rw [if_pos bad] at three
    exact ⟨pre,err,three⟩
  rw [if_neg bad,if_neg bad]
  rw [if_neg bad] at three
  obtain ⟨four,length,out,b⟩ := bound_effect _ base three
  rw [rem,left,sz] at four
  have safe := pre.trans b
  by_cases large : remaining s < sizeWord s
  · rw [if_pos large,if_pos large,run_append,run_append,run_append]
    rw [if_pos large] at four
    exact ⟨safe,out.trans err,four⟩
  rw [if_neg large,if_neg large,run_append,run_append,run_append,run_append]
  rw [if_neg large] at four
  obtain ⟨five,kind,actual,code,c⟩ := kind_effect _ base four
  exact ⟨safe.trans c,code.trans (out.trans err),five,actual.trans (length.trans sz),kind.trans safe.kind⟩

end Discv5.Step.RISCV64
