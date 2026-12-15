import Proofs.Discv5ShellReceiveMacOSX86PairDatagram
import Proofs.Discv5ShellReceiveMacOSX86SelectAlloc
import Proofs.Discv5ShellReceiveMacOSX86SelectArguments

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

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}


structure LiveTable (table : DescriptorTable) (size : Nat) : Prop where
  fits : size < 2^31
  valid : ∀ fd identity, table fd = some identity → fd.toNat < size

structure PairBounds (x y : Val) (size : Nat) : Prop where
  socket : x.toNat < size
  queue : y.toNat < size
  limit : size < 2^31
  distinct : x.toNat ≠ y.toNat

theorem pair_bounds (layout : RequestLayout s req) (fresh : Fresh table q)
    (owner : Owns table req.socket) (live : LiveTable (reserve table q) size) :
    PairBounds (socketWord s) q.fd.toBitVec size := by
  have a := live.valid _ _ (MacOSQueue.reserve_preserves_socket table q req.socket fresh owner)
  have b := live.valid q.fd q.identity (by simp [reserve])
  have limit := live.fits
  have sep : req.socket.descriptor.toNat ≠ q.fd.toNat := by
    intro eq
    have same : req.socket.descriptor = q.fd := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq eq)
    unfold Owns at owner
    rw [same,fresh.free] at owner
    contradiction
  have socket : (socketWord s).toNat = req.socket.descriptor.toNat := by
    have bits := congrArg UInt32.toBitVec layout.socket
    change ((s.mem.readSize .q s.regs.rdi).truncate 32) =
      req.socket.descriptor.toBitVec.truncate 32 at bits
    change req.socket.descriptor.toBitVec.toNat < size at a
    unfold socketWord lowDword
    rw [bits]
    change _ = req.socket.descriptor.toBitVec.toNat
    simp only [BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth]
    omega
  exact ⟨by rw [socket]; exact a,b,limit,by rw [socket]; exact sep⟩

theorem retry_descriptor (input : PairInput s q m) (y : BitVec 16) :
    (reported s m 0 y).readSize .d (sp s+152) = socketWord s := by
  have f := (Field.refl s 152 4 m).store 158 .w 0 (by decide) (by decide) (by decide)
  have k := f.store 166 .w (y.zeroExtend 64) (by decide) (by decide) (by decide)
  rw [reported,writePairPoll,BitVec.add_assoc,BitVec.add_assoc]
  exact k.dword.trans input.socket.1

theorem ThroughPoll.retry {abi : PollABI} {result : RegisterOutput reg} {tr : Trace}
    {nonzero : flags ≠ 0} {notOne : flags ≠ 1}
    {out : PairOutput (PairPollResult.unreliableQueue (due := due) (origin := origin) flags nonzero notOne)}
    (run : ThroughPoll s exports process api c old abi r q result out tr v) :
    v.mem.readSize .d (sp s+152) = socketWord s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,setup,_,_,mem⟩ := run
  rw [mem];exact retry_descriptor setup.2 flags

def DisableSet (s u : Cpu) (exports : String → Val) (p : ProcessView) (old : CancelState)
    (abi : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ pre w tail, tr = pre ++ tail ∧ Segment s.rip (continuation s) u pre w ∧
    Invocation s exports Site.disableAllocate w (.cancelState 0 0) abi
      (setCancelReturn p (pushed s 433 w.mem) 0 (cancelWord old)) tail v

theorem mask_set (a : Layout s process) (h : At s exports u 429)
    (held : Held s process old q bitmap u.mem) (abi : NativeVolatile) :
    ∃ tr v, DisableSet s u exports process old abi tr v ∧ tr.length = 4 ∧ At s exports v 438 ∧
      Held s process old q bitmap v.mem ∧ v.mem = pushed s 433 u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  have first := h.retire a.outside 76 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ (by decide +kernel)
  have f := clear_reg h.live .rdi 2
  have x : At s exports (clearReg u .rdi 2) 431 := f.advance h rfl rfl rfl
  have second := x.retire a.outside 77 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩ (by decide +kernel)
  let w := clearReg (clearReg u .rdi 2) .rsi 2
  have g := clear_reg x.live .rsi 2
  have point : At s exports w 433 := g.advance x rfl rfl rfl
  have args : stackRequest .cancellationState w = .cancelState 0 0 := by
    simp only [w,stackRequest,request,g.result,f.result];rfl
  obtain ⟨tail,v,call,k,post⟩ := invoke point a Site.disableAllocate _ args abi
    (setCancelReturn process (pushed s 433 w.mem) 0 (cancelWord old)) (pushed_frame s 433 w.mem process)
  have mem : v.mem = pushed s 433 u.mem :=
    post.memory.trans (congrArg (pushed s 433) (g.mem.trans f.mem))
  refine ⟨_,v,⟨_,w,tail,rfl,first.append second,call⟩,by simp [k],post.active,?_,mem,?_,?_⟩
  · rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push a 433)
  · rw [post.error,show w.regs = _ from g.result,f.result];rfl
  · rw [post.ready,show w.regs = _ from g.result,f.result];rfl


end Timer

end Discv5.ShellReceive.MacOS.X86_64
