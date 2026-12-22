import ImportedProofs.Secp256k1Sign.StepPreflightX86_64
import ImportedProofs.Secp256k1Sign.StepClockStoreX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_live_before)
open Crypto.X86_64 (byteView)

variable {l : LinkLayout} {base : Word} {s : Cpu} {A : Crypto.Baseline.Authority}

def compareOps := clockTest.take 3
def selectOp : Instr := ⟨.cmov .b .q .rax (.reg .rcx),4⟩

theorem compare_pc (pc : s.rip = base+537) (live : s.ms = none) :
    (execute compareOps s).rip = base+551 := by
  simp only [compareOps,clockTest,List.take_succ_cons,List.take_zero,execute,
    List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_reg_mem .q .rcx _ (by exact live) rfl,
    step_cmp_reg_reg .q .rax .rcx (by exact live)]
  simp [pc,BitVec.add_assoc]

theorem clock_replay (pc : s.rip = base+537) (live : s.ms = none)
    (code : Installed l A.executable base s)
    (sep : ∀ p, A.executable p → ¬A.writable p)
    (data : DataGrants A (clockTest ++ clockStores) s) :
    let ops := clockTest ++ clockStores
    let t := execute ops s
    Installed l A.executable base t ∧ ∃ events, Replay A s ops events t := by
  have h : Matches l clockSites := clock_decoded l
  have f := Fragment.atOffset (base := base) 537 compareOps (h.slice 0 _ _ rfl)
    (by decide +kernel) pc
  have a := time_effect s base pc live
  have split : clockTest = compareOps ++ [selectOp] := rfl
  rw [data_grants_append,split,data_grants_append] at data
  obtain ⟨⟨ipre,_⟩,stores⟩ := data
  obtain ⟨ip,_,ok,_⟩ := a
  rw [split,execute_append] at ip ok
  rw [execute_append] at stores
  obtain ⟨⟨before,r⟩,mem⟩ := (f (execute_live_before _ _ ok)).replay code sep ipre
  let u := execute compareOps s
  have atMove : u.ms = none := execute_live_before [selectOp] u ok
  have hit : decodeAt l 551 = some selectOp := h (551,selectOp)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (.head _))))
  have fetch := mem.instruction (n := 551) (compare_pc pc live) hit
  have ready : Installed l A.executable base (step selectOp u) := by
    rw [selectOp,select_time atMove]
    exact ⟨mem.fit,mem.loaded,mem.executable⟩
  have g := Fragment.atOffset (base := base) 555 clockStores (h.slice 4 _ _ rfl)
    (by decide +kernel) ip
  have done := (store_effect _ base ip ok).live
  obtain ⟨⟨after,rest⟩,out⟩ := (g done).replay ready sep stores
  have last : Replay A u (selectOp :: clockStores) ((u.rip,selectOp,[]) :: after)
      (execute clockStores (step selectOp u)) := by
    refine .next atMove fetch (.inr rfl) rfl ⟨?_,by simp⟩ rest
    rintro _ ⟨k,hk,rfl⟩
    exact fetch.1 k hk
  dsimp only
  rw [split,List.append_assoc,execute_append]
  exact ⟨out,_,r.append last⟩

theorem clock_fetch (pc : s.rip = base+537)
    (live : s.ms = none) (code : Installed l A.executable base s)
    (sep : ∀ p, A.executable p → ¬A.writable p) (data : DataGrants A (clockTest ++ clockStores) s)
    (apart : ClockSpace s.regs.rbx s.regs.r13) :
    let ops := clockTest ++ clockStores
    let t := execute ops s
    BeforeReseed base s t (now s) ∧
      ClockWords (byteView t.mem) s.regs.rbx s.regs.r13 s.regs.r14 (now s) ∧
      Installed l A.executable base t ∧ ∃ events, Replay A s ops events t := by
  intro ops t
  have w : BeforeReseed base s t (now s) := clock_effect s base pc live
  obtain ⟨image,trace⟩ := clock_replay pc live code sep data
  refine ⟨w,?_,image,trace⟩
  rw [w.memory]
  exact clock_words _ _ _ _ _ apart

end Discv5.Step.X86_64
