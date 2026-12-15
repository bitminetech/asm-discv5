import Proofs.Discv5ShellReceiveMacOSX86PairFlagStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

variable {origin due : Nat} {process : ProcessView} {m : Mem}
    {poll : PairPollResult due origin} {socket flags : BitVec 16}

theorem flags_route_stage (a : Layout s process) (t : Targets s) (h : At s exports u 388)
    (sign : errorBit u = false) (mem : u.mem = reported s m socket flags)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, tr.length ≤ 7 ∧ Segment s.rip (continuation s) u tr v ∧ v.mem = u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ At s exports v (if socket = 0 ∧ flags ≠ 1 then 429 else 598) ∧
      v.regs.r14 = socket.zeroExtend 64 ∧ Stage watch s exports u v l l 7 [] := by
  obtain ⟨pre,w,k,run,point,same,regs⟩ := h.sign a.outside 69 70 (by decide +kernel)
    (by decide +kernel) 194 6 590 396 (by decide +kernel) (by decide +kernel) (by decide) rfl t.lookup
  rw [sign] at point
  obtain ⟨first,second⟩ := reported_flags s m socket flags
  obtain ⟨mid,x,n,body,post,keep,err,ready⟩ :=
    socket_branch point a t (by rw [same,mem]; exact first)
  have start := Stage.silent run current area same k (pair_sign_silent h run k)
  have midRun := socket_stage point body n keep start.loaded area
  by_cases zero : socket = 0
  · rw [if_pos zero] at post
    obtain ⟨tail,v,l,branch,dest,write,r⟩ :=
      timer_branch post a t (by rw [keep,same,mem]; exact second)
    have route : (if flags = 1 then 598 else (429 : Nat)) =
        (if socket = 0 ∧ flags ≠ 1 then 429 else 598) := by
      by_cases one : flags = 1 <;> simp [zero,one]
    have last := timer_stage post branch l write midRun.loaded area
    rw [route] at dest
    exact ⟨_,v,by simp [k,n,l],(run.append body).append branch,write.trans (keep.trans same),
      by rw [r,err,regs],dest,by rw [r,ready],(start.append midRun).append last⟩
  · rw [if_neg zero] at post
    exact ⟨_,x,by simp [k,n],run.append body,keep.trans same,by rw [err,regs],
      by rw [if_neg (fun h => zero h.1)];exact post,ready,(start.append midRun).widen (by decide)⟩

theorem pair_route_stage (a : Layout s process) (t : Targets s) (h : At s exports u 388)
    (zero : u.regs.r14 = 0) (out : PairOutput poll)
    (value : u.regs.rax = out.value) (mem : u.mem = pairMemory s process m poll)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, tr.length ≤ 7 ∧ Segment s.rip (continuation s) u tr v ∧ v.mem = u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ PairRoute s exports process v poll ∧ Stage watch s exports u v l l 7 [] := by
  have low : errorBit u = (out.value.truncate 32).getLsbD 31 := by
    rw [errorBit,value,BitVec.truncate,BitVec.getLsbD_setWidth]; rfl
  have word := out.low
  cases poll with
  | pending | canceled => cases word
  | error err valid =>
    have sign : errorBit u = true := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,run,point,same,regs⟩ := h.sign a.outside 69 70 (by decide +kernel)
      (by decide +kernel) 194 6 590 396 (by decide +kernel) (by decide +kernel) (by decide) rfl t.lookup
    rw [sign] at point
    exact ⟨_,v,by omega,run,same,by rw [regs],⟨point,by rw [regs,zero],
      by rw [same,mem];exact read_errno _ _ err⟩,
      (Stage.silent run current area same n (pair_sign_silent h run n)).widen (by decide)⟩
  | socket x y ready =>
    have sign : errorBit u = false := by
      rw [low,← Option.some.inj word]
      change ((readyDescriptorCount x y).truncate 32).getLsbD 31 = false
      unfold readyDescriptorCount
      split <;> split <;> decide
    obtain ⟨tr,v,n,body,same,e,point,flags,path⟩ := flags_route_stage (socket := x) (flags := y) (m := m) a t h sign mem current area
    rw [if_neg (fun h => ready h.1)] at point
    exact ⟨tr,v,n,body,same,e,⟨point,flags⟩,path⟩
  | elapsed =>
    have sign : errorBit u = false := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,body,same,e,point,flags,path⟩ := flags_route_stage (socket := 0) (flags := 1) (m := m) a t h sign mem current area
    rw [if_neg (fun h => h.2 rfl)] at point
    exact ⟨tr,v,n,body,same,e,⟨point,flags⟩,path⟩
  | unreliableQueue y _ notOne =>
    have sign : errorBit u = false := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,body,same,e,point,flags,path⟩ := flags_route_stage (socket := 0) (flags := y) (m := m) a t h sign mem current area
    rw [if_pos ⟨rfl,notOne⟩] at point
    exact ⟨tr,v,n,body,same,e,⟨point,flags⟩,path⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
