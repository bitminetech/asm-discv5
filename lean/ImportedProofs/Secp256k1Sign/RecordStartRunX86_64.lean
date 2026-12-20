import ImportedProofs.Secp256k1Sign.RecordMeasureX86_64

namespace Discv5.RecordBuild.X86_64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

def statePtr (s : Cpu) := s.regs.rdi
def workPtr (s : Cpu) := s.regs.rsp - 2168#64

variable {l : LinkLayout} {s : Cpu} {x : Input} {sk : Vector UInt8 32}

structure Started (l : LinkLayout) (x : Input) (sk : Vector UInt8 32) (s : Cpu) : Prop where
  loaded : Entered s (execute entry s)
  edge : execute (entry ++ [branch .sequence l]) s = sequenceCall l s
  reached : AtSequence l s (sequenceCall l s)
  kept : StateKept (byteView s.mem) (byteView (sequenceCall l s).mem) (statePtr s)
  table : StateInput (byteView (sequenceCall l s).mem) (statePtr s) x sk
  ptr : (sequenceCall l s).regs.rbx = statePtr s
  seq : (sequenceCall l s).regs.rsi = x.seq.toBitVec

theorem start_record (l : LinkLayout) (data : StateInput (byteView s.mem) (statePtr s) x sk)
    (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofInt 64 (targetOffset l .sequence)) = true)
    (apart : ∀ i < 2096, 48 ≤ (statePtr s + BitVec.ofNat 64 i - savedBase s).toNat)
    (link : ∀ i < 2096, 8 ≤ (statePtr s + BitVec.ofNat 64 i - (s.regs.rsp - 2176#64)).toNat) :
    Started l x sk s := by
  have loaded := entry_effect s live
  have reached := at_sequence l loaded (fun j => by
    have h := apart (104+j.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h)
  have kept : StateKept (byteView s.mem) (byteView (sequenceCall l s).mem) (statePtr s) := by
    intro i hi
    rw [reached.memory]
    have off := frame_saved_outside .entry s _ (apart i hi)
    rw [frame_saved_memory] at off
    simp only [byteView,Arm64.Memory.ofFn,store64_outside _ _ _ _ (link i hi),off]
  refine ⟨loaded,?_,reached,kept,data.keep kept,?_,?_⟩
  · rw [Crypto.Poly1305.X86_64.execute_append]
    exact enter_effect .sequence l s.rip _ loaded.live loaded.pc target
  · exact loaded.state
  · rw [reached.seq,byteView_read64];exact data.sequence

theorem Started.payload {a : RLPUInt.X86_64.Authority} {auth : RLPBytes.X86_64.Authority}
    (h : Started l x sk s) (g : SeedGrant a s.rip (statePtr s) (workPtr s) (sequenceCall l s))
    (grant : LoopGrant auth s.rip (statePtr s) (workPtr s)) (target : canonical (s.rip + 327) = true) :
    ∃ t events history u, EncodedSequence a x (sequenceCall l s) t events ∧
      Rounds auth l s.rip (statePtr s) (workPtr s) x sk (step initIndex t) x.entries.length history u ∧
      Head s.rip (statePtr s) (workPtr s) x sk x.entries.length (s.rip + 95) (payload x) (execute gate u) ∧
      LocalWrite (workPtr s) true (byteView (sequenceCall l s).mem) (byteView (execute payloadGuard (execute gate u)).mem) ∧
      Measured s.rip (statePtr s) (workPtr s) x sk s (execute payloadGuard (execute gate u)) := by
  have sp : (sequenceCall l s).regs.rsp + 8#64 = workPtr s := by rw [h.reached.stack,workPtr];bv_omega
  obtain ⟨t,events,history,u,done,rounds,last,touched,result⟩ := encode_payload (l := l) g h.table h.ptr
    h.reached.dst sp h.seq h.reached.back grant target
  refine ⟨t,events,history,u,done,rounds,last,touched,h.kept.trans result.kept,result.ptr,result.stack,
    result.live,result.direction,result.size,result.prior,?_,result.proceed⟩
  intro large
  obtain ⟨pc,rc,frame⟩ := result.decline large
  exact ⟨pc,rc,frame.surround h.kept (fun _ _ => rfl)⟩

end Discv5.RecordBuild.X86_64
