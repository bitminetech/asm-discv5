import Proofs.Discv5ShellReceiveMacOSX86ReceiptBranch

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}


structure Targets (s : Cpu) : Prop where
  lookup : canonical (s.rip+590) = true
  release : canonical (s.rip+598) = true

def RegistrationRoute (s : Cpu) (exports : String → Val) (p : ProcessView) (v : Cpu) :
    Registration origin due → Prop
  | .systemError err _ => At s exports v 590 ∧ v.mem.readSize .d p.errnoAddress = err.toBitVec.zeroExtend 64
  | .receiptError err _ => At s exports v 598 ∧ v.regs.r13 = err.toBitVec.zeroExtend 64
  | .queued .. | .active .. => At s exports v 334 ∧ v.regs.r13 = 0

theorem data_route (h : At s exports u 309) (a : Layout s process) (t : Targets s)
    (sign : errorBit u = false) (value : Val) (data : u.mem.readSize .q (sp s+80) = value) :
    ∃ tr v, tr.length = 6 ∧ Segment s.rip (continuation s) u tr v ∧ v.mem = u.mem ∧ v.regs.r14 = 0 ∧
      At s exports v (if value = 0 then 334 else 598) ∧ v.regs.r13 = value := by
  obtain ⟨front,w,k,run,point,mem,zero⟩ := sign_branch h a t.lookup
  rw [sign] at point
  obtain ⟨tail,v,n,body,post,keep,ready,code⟩ := receipt_branch point a t.release
  rw [mem,data] at post code
  exact ⟨_,v,by simp [k,n],run.append body,keep.trans mem,ready.trans zero,post,code⟩

theorem registration_route (h : At s exports u 309) (a : Layout s process)
    (t : Targets s) (f : checkReceipt s process u reg) :
    ∃ tr v, tr.length ≤ 6 ∧ Segment s.rip (continuation s) u tr v ∧ v.mem = u.mem ∧
      v.regs.r14 = 0 ∧ RegistrationRoute s exports process v reg := by
  cases reg with
  | systemError err valid =>
    obtain ⟨sign,read⟩ := f
    obtain ⟨front,w,k,run,point,mem,zero⟩ := sign_branch h a t.lookup
    rw [sign] at point
    exact ⟨_,w,by omega,run,mem,zero,point,by rw [mem];exact read⟩
  | receiptError err valid =>
    obtain ⟨sign,data⟩ := f
    obtain ⟨tr,v,k,run,mem,zero,point,code⟩ := data_route h a t sign _ data
    have nz : err.toBitVec.zeroExtend 64 ≠ 0 := by
      intro eq
      have n := congrArg BitVec.toNat eq
      change (err.toBitVec.zeroExtend 64).toNat = 0 at n
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at n
      have pos : 0 < err.toBitVec.toNat := valid.1
      omega
    rw [if_neg nz] at point
    exact ⟨tr,v,by omega,run,mem,zero,point,code⟩
  | queued | active =>
    obtain ⟨sign,data⟩ := f
    obtain ⟨tr,v,k,run,mem,zero,point,code⟩ := data_route h a t sign _ data
    rw [if_pos rfl] at point
    exact ⟨tr,v,by omega,run,mem,zero,point,code⟩

structure TimerABI where
  setup : SetupABI
  register : NativeVolatile

def RegistrationRun (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : TimerABI) (r : QueueOutput) (q : Queue)
    (response : RegisterOutput reg) (tr : Trace) (u v : Cpu) :=
  ∃ start call tail w, tr.timed = start ++ call ++ tail ∧
    SetupRun s exports p api c old abi.setup r {tr with timed := start} u ∧
    RegisterRun s u exports p q response abi.register call w ∧ Segment s.rip (continuation s) w tail v

theorem registration (e : Entry s exports process api rights req) (t : Targets s)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (loc : Location s process q) {table : DescriptorTable} (fresh : Fresh table q)
    (owner : Owns table req.socket) (response : RegisterOutput reg) :
    ∃ tr u v, RegistrationRun s exports process api c old abi r q response tr u v ∧ tr.length ≤ 75 ∧
      ClockGranted s api rights tr.clock ∧ u.regs.r15.toNat = due ∧
      Held s process old q 0 v.mem ∧ OwnsQueue old table q ∧ Owns (reserve table q) req.socket ∧
      v.regs.r14 = 0 ∧ RegistrationRoute s exports process v reg ∧
      v.mem = registerMemory s process (pushed s 304 (registerInput s u)) reg := by
  obtain ⟨start,u,run,k,grant,point,tick,held,owns⟩ := setup e mode old abi.setup opened loc fresh
  obtain ⟨call,w,body,n,site,kept,check,mem⟩ := register_run e.layout point held response abi.register
  obtain ⟨tail,v,j,branch,same,zero,route⟩ := registration_route site e.layout t check
  refine ⟨{start with timed := start.timed ++ call ++ tail},u,v,
    ⟨start.timed,call,tail,w,rfl,run,body,branch⟩,?_,grant,tick,by rw [same];exact kept,owns,
    MacOSQueue.reserve_preserves_socket table q req.socket fresh owner,zero,route,same.trans mem⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
