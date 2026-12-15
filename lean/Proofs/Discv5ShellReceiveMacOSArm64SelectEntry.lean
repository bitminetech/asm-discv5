import Proofs.Discv5ShellReceiveMacOSArm64SelectArgs

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

structure SelectABI where
  choice : SetABI
  enable : ABICompletion
  wait : ABICompletion

def ToSelect (c : Context) (s : State) (old : CancelState) (abi : SelectABI) (p : Address)
    (trace : List Observation) (t : State) :=
  ∃ front v mid w tail, trace = front ++ mid ++ tail ∧
    SetRun c s old abi.choice p front v ∧ EnableSelectRun c v old abi.enable mid w ∧
    Segment c.base c.stop w tail t

structure AtSelect (c : Context) (s t : State) (p : Address) (x y : BitVec 32) : Prop where
  live : Active c t
  site : t.pc = sitePC c.base 131
  kept : Kept s t
  ready : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  err : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  pointer : t.mem.read64 (c.sp+264) = p
  image : SetImage t.mem p x.toNat y.toNat
  delta : Changes (setWrites c p x y) s.mem t.mem
  args : request (.common .select) t = waitSet p x y

theorem to_select (a : Area c) (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (release : ReleaseSpace c s.mem old q)
    (abi : SelectABI) :
    ∃ trace t, ToSelect c s old abi p trace t ∧ trace.length = 43 ∧ AtSelect c s t p x y := by
  obtain ⟨front,v,init,n,prepared⟩ := set_run a point space socket queue first release.close.queue old abi.choice
  have mode : SavedMode c v old := ⟨prepared.delta.readable _ _ release.readable,
    (set_frame32 a space prepared.delta 224 (by decide)).trans release.mode⟩
  obtain ⟨mid,w,run,k,live,pc,f,ready,err,high⟩ := enable_select prepared.live mode prepared.site abi.enable
  obtain ⟨tail,t,j,path,active,site,g,args,flags,code⟩ := select_args (p := p) live pc (high.trans prepared.high)
    (by rw [f.memory];exact prepared.delta.readable _ _ release.close.bitmap)
    (by rw [f.memory];exact prepared.pointer)
  refine ⟨_,t,⟨front,v,mid,w,tail,rfl,init,run,path⟩,by simp [n,k,j],active,site,
    (prepared.kept.trans f.args).trans g.args,flags.trans (ready.trans prepared.ready),
    code.trans (err.trans prepared.err),?_,?_,?_,args⟩
  · rw [g.memory,f.memory]; exact prepared.pointer
  · rw [g.memory,f.memory]; exact prepared.image
  · rw [g.memory,f.memory]; exact prepared.delta

structure LiveTable (table : DescriptorTable) (n : Nat) : Prop where
  fits : n < 2^31
  valid : ∀ fd identity, table fd = some identity → fd.toNat < n

structure PairBounds (x y : BitVec 32) (n : Nat) : Prop where
  socket : x.toNat < n
  queue : y.toNat < n
  limit : n < 2^31
  distinct : x.toNat ≠ y.toNat

theorem pair_bounds {table : DescriptorTable} {n : Nat}
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (live : LiveTable (reserve table q) n) :
    PairBounds req.socket.descriptor.toUInt32.toBitVec (q.fd.toBitVec.truncate 32) n := by
  have a := live.valid _ _ (Discv5.ShellReceive.MacOSQueue.reserve_preserves_socket
    table q req.socket fresh owner)
  have b := live.valid q.fd q.identity (by simp [reserve])
  have limit := live.fits
  have sep : req.socket.descriptor.toNat ≠ q.fd.toNat := by
    intro eq
    have same : req.socket.descriptor = q.fd := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq eq)
    unfold Owns at owner
    rw [same,fresh.free] at owner
    contradiction
  change PairBounds (req.socket.descriptor.toBitVec.truncate 32) (q.fd.toBitVec.truncate 32) n
  change req.socket.descriptor.toBitVec.toNat < n at a
  change q.fd.toBitVec.toNat < n at b
  change req.socket.descriptor.toBitVec.toNat ≠ q.fd.toBitVec.toNat at sep
  refine ⟨?_,?_,limit,?_⟩ <;> simp only [BitVec.truncate,BitVec.toNat_setWidth] <;> omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
