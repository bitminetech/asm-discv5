import Proofs.Discv5ShellReceiveMacOSArm64NoSetStage
import Proofs.Discv5ShellReceiveMacOSArm64SelectUnavailable

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

open Discv5.ShellReceive (DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {due : Nat} {req : ReceiveRequest} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration samples.origin due}
    {poll : PairPollResult due samples.origin} {u : State} {start : StartTrace}


variable {trace : Trace} {actions : List Action}

open Discv5.ShellReceive.MacOSQueue (Ownership)

open Discv5.ShellReceive (validError)

theorem Execution.no_set_physical {flags : BitVec 16} {nz : flags ≠ 0} {bad : flags ≠ 1}
     (h : Execution s exports api samples trace actions t)
    (e : TimerLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due)
    (head : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s p req) (apart : SocketApart s p)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (result : RegisterOutput reg) (receipt : reg.copyout = some (registrationReceipt 0))
    (wait : ABICompletion) (output : PairOutput (PairPollResult.unreliableQueue (due := due)
      (origin := samples.origin) flags nz bad))
    (choice : SetABI) (err : UInt32) (positive : validError .macos err) (owners : Address → Option Nat)
    (idle : IdleArea watch (context s exports p))
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : ∀ a, (Binding.LoaderByte (s.pc-Linked.base) (savedBase s) a ∨ watch a) → Apart a (s.readReg64 .x0) 8) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    let event := nativeIdle err
    let words := selectWords (readFD req).toNat (timerFD q).toNat
    ∃ w dest j checks z ys more,
      BeforeImport s exports api samples trace w ∧
      GuardChoice c samples k j checks ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid samples.origin ∧
      Disarmed old table q due ∧ Owns table req.socket ∧
      Lifetime.Restores (Lifetime.installed table owners old q) table owners old q req.socket ∧
      Completion req (samples.wait s) samples.origin event ∧
      event ≠ .idle 0 ∧
      Now.ReturnedFrame s z ∧ EventImage z.mem (s.readReg64 .x2) event ∧
      (xs ++ ys).length ≤ 274 ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
        ys more z
        ((checks ++ pollChecks c old abi r reg result wait output) ++
          noSetChecks c old q choice words err abi.lookup abi.release) ∧
      Physical s exports api l.binder samples l.writes trace (xs ++ ys)
        ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) ++ more) z := by
  obtain ⟨w,dest,j,checks,v,ys,more,pre,guard,⟨_,run⟩,saved,act,space,memory,route,_,armed,kept,time,valid,
    loaded,len,pc,args,beginning,scaled,cert,path⟩ :=
    h.poll_physical e layout last init mode head frame b apart fresh owner old abi opened
      result receipt wait output area handler socket
  have fd := memory.effect.readable _ _ (canRead_slice _ _ 200 4 _ (by decide) frame)
  obtain ⟨_,z,_,_,back,img,stage⟩ :=
    no_set_stage e.area act route.1 space e.wait.event route.2 fd err choice abi.lookup abi.release
      loaded area handler idle
  have actual := idle_code_edits img stage.loaded idle
  obtain ⟨tail,events,n,steps⟩ := stage.path
  have length : countWords (context s exports p) v = selectWords (readFD req).toNat (timerFD q).toNat := by
    unfold countWords socketFD queueFD
    rw [space.fd]
    change selectWords (v.mem.read32 (savedBase s+200)).toNat _ = _
    rw [run.socket_fd b];rfl
  rw [length] at steps
  have binder : (j.polled (context s exports p)).binder = l.binder := guard.binder
  rw [binder] at steps
  have total := path.append steps.run
  rw [List.append_assoc,List.append_assoc] at total
  exact ⟨w,dest,j,checks,_,ys ++ tail,more ++ events,pre,guard,armed,kept,time,valid,
    ⟨.exitPoll ..,detached old fresh⟩,owner,Lifetime.no_buffer old owners fresh owner,
    .selectAllocationError due mode err positive,native_idle_nonzero err positive,
    returned_edits (Now.restored_entry saved back) _,actual,
    by rw [← List.append_assoc,List.length_append];omega,pc,args,beginning,scaled,cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
