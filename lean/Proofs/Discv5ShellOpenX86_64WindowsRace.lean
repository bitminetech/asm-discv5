import Proofs.Discv5ShellOpenX86_64WindowsNativePeer
import Proofs.Discv5ShellOpenX86_64WindowsAmbient

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows


open Discv5.ShellReceive.X86_64.Linux (patch fetch ReadOutside WriteOutside)

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

theorem Runs.peer {old last} {initial : Cpu} {a : Val} {trace} (entry : Entry g ep initial)
    (peer : Peer initial a) (b : BitVec 8)
    (run : Runs c flags initial s trace log t old last)
    (safe : TraceWithin initial trace) :
    Runs c flags (patch initial a b) (patch s a b) trace log (patch t a b) old last := by
  have ret := peer_return entry peer b
  have target := patch_api entry peer b
  induction run with
  | done => exact .done _
  | @ordinary s t u old last tr effects i instr live running pc bytes decoded retired tail ih =>
    have front : (Observation.user (observe s instr)).Within initial := safe _ (.head _)
    obtain ⟨rd, wr⟩ := front.2.peer peer
    have code := patch_fetch_span b peer (parent_fetch_within entry pc (slot_bounds i))
    rw [bytes] at decoded
    obtain ⟨obs, stepEq⟩ := patch_user i s instr a b decoded live rd wr
    rw [← obs]
    refine .ordinary i instr live (by rw [ret]; exact running) pc (code.trans bytes) ?_ ?_ (ih (fun x h => safe x (.tail _ h)))
    · rwa [code, bytes]
    · rw [stepEq, retired]
  | @sockaddr s t u old last tr effects calls pc running link stack completed tail ih =>
    have helper : TraceWithin initial (calls.map .sockaddr) :=
      fun x h => safe x (List.mem_append.mpr (.inl h))
    refine .sockaddr pc (by rw [ret]; exact running) ?_ stack (sockaddr_run_patch (initial := initial) b peer entry.sockaddrCodeValid completed helper)
      (ih (fun x h => safe x (List.mem_append.mpr (.inr h))))
    exact (patch_link entry peer b stack).trans link
  | @endpoint s t u old last tr effects calls pc running link stack completed tail ih =>
    have helper : TraceWithin initial (calls.map .endpoint) :=
      fun x h => safe x (List.mem_append.mpr (.inl h))
    refine .endpoint pc (by rw [ret]; exact running) ?_ stack (endpoint_run_patch (initial := initial) b peer entry.endpointCodeValid completed helper)
      (ih (fun x h => safe x (List.mem_append.mpr (.inr h))))
    exact (patch_link entry peer b stack).trans link
  | @thunk s t u tr effects old last op live running pc bytes decoded retired tail ih =>
    obtain ⟨same, stepEq⟩ := patch_import entry peer b op pc live
    refine .thunk op live (by rw [ret]; exact running) pc (same.trans bytes) (by rwa [same]) ?_
      (ih (fun x h => safe x (.tail _ h)))
    rw [stepEq, retired]
  | @native s u tr effects old last op live running pc stack license tail ih =>
    have front : (Observation.native s.rip s.regs.rsp op (arguments s op)
        ((flags op).homeWrites.map (fun x => x.1.val))).Within initial := safe _ (.head _)
    obtain ⟨_, rd, wr, _, args⟩ := front
    have same := patch_call b op peer args
    have result := ih (fun x h => safe x (.tail _ h))
    rw [← patch_resume b c flags op old peer args rd wr] at result
    have run := Runs.native (owner := patch initial a b) (s := patch s a b) op live
      (by rw [ret]; exact running) (by rw [target]; exact pc) stack license result
    rw [same] at run
    exact run

theorem Finished.peer {a : Val} {trace} (entry : Entry g ep s) (away : Peer s a)
    (b : BitVec 8) (run : Finished c flags s t trace log) (safe : TraceWithin s trace) :
    Finished c flags (patch s a b) (patch t a b) trace log := by
  unfold Finished
  rw [peer_return entry away b]
  exact ⟨⟨_, run.1.choose_spec.peer entry away b safe⟩, run.2⟩

def Outside (a p : Val) (n : Nat) : Prop := ∀ i < n, a ≠ p + BitVec.ofNat 64 i

def CallOutside (a sp : Val) : Call → Prop
  | .startup _ p => Outside a p 408
  | .setOption _ _ _ ptr _ _ => Outside a ptr 4 ∧ Outside a (sp + 40) 4
  | .ioctl _ _ ptr _ => Outside a ptr 4
  | .bind _ ptr len _ => Outside a ptr len.toNat
  | .name _ ptr len _ => Outside a ptr 128 ∧ Outside a len 4
  | _ => True

def RaceFree (a : Val) : Observation → Prop
  | .user access | .sockaddr access | .endpoint access =>
    Outside a access.pc access.width ∧ ReadOutside a access ∧ WriteOutside a access
  | .thunk pc slot => Outside a pc 6 ∧ Outside a slot 8
  | .native pc sp _ call _ => a ≠ pc ∧ Outside a sp 8 ∧ Outside a (sp + 8) 32 ∧ CallOutside a sp call

theorem eventApart {a : Val} {obs : Observation} (entry : Entry g ep s) (peer : Peer s a)
    (safe : obs.Within s) : RaceFree a obs := by
  have code {pc n} (h : FetchWithin s pc n) : Outside a pc n :=
    fun i fit same => peer.1 (same ▸ h i fit)
  cases obs with
  | user | sockaddr | endpoint => exact ⟨code safe.1, safe.2.peer peer⟩
  | thunk pc slot =>
    obtain ⟨op, rfl, rfl⟩ := safe
    exact ⟨fun i hi eq => (peer.2.2.2 op).1 (eq ▸ Discv5.Bucket.X86_64.offset_in (entry.stubValid op) hi),
      fun i hi eq => (peer.2.2.2 op).2.1 (eq ▸ Discv5.Bucket.X86_64.offset_in (entry.iatValid op) hi)⟩
  | native pc sp op call home =>
    obtain ⟨rfl, rd, wr, _, native⟩ := safe
    refine ⟨(peer.2.2.2 op).2.2, peer_input peer rd, peer_output peer wr, ?_⟩
    cases call with
    | socket | close | cleanup | lastError => trivial
    | startup => exact peer_output peer native
    | setOption => exact ⟨peer_input peer native.1, peer_input peer native.2⟩
    | ioctl => exact peer_input peer native.1
    | bind => exact peer_input peer native
    | name => exact ⟨peer_output peer native.1, peer_input peer native.2.1⟩


end Discv5.ShellOpen.X86_64.Windows
