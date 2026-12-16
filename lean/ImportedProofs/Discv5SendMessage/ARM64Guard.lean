import ImportedProofs.Discv5SendMessage.ARM64Fields
import ImportedProofs.Discv5SendMessage.Loans
import Equal.Discv5PacketEncodeARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline

set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {s : State}

def EncoderArgs (s : State) (e : PacketEncode.Layout) : Prop :=
  s.readReg64 .x0 = e.head ∧
  s.readReg64 .x1 = e.dest ∧
  s.readReg64 .x2 = e.key ∧
  s.readReg64 .x3 = e.message.base ∧
  s.readReg64 .x4 = e.packet.base

structure ReadAccess (s : State) (l : Layout) : Prop where
  read : ∀ a, Layout.WordIn l.scratch a → s.mem.canRead a 8 = true

theorem outside (v : l.Valid i) (arch : l.isa = .arm64) (ptr : s.sp = l.childSP)
    {addr : Address} (word : Layout.WordIn l.scratch addr) :
    PacketEncode.ARM64.OutsideStack s addr := by
  have fits : 96 ≤ l.frame.depth := by
    simp [Layout.frame,PacketEncode.Frame.depth,arch]
  unfold PacketEncode.ARM64.OutsideStack Discv5.Bucket.ARM64.stack
  rw [ptr]
  exact Layout.scratch_away v fits word

theorem encoder_guard (v : l.Valid i) (arch : l.isa = .arm64) (ptr : s.sp = l.childSP)
    (access : ReadAccess s l) {count : Word}
    (abi : EncoderArgs s (l.encoder (selected i) count))
    (data : PacketEncode.Arguments s.mem (l.encoder (selected i) count) (packet i (material i))) :
    let e := l.encoder (selected i) count
    PacketEncode.ARM64.GuardInputs s 0#64 e.recordCount
      (BitVec.ofNat 64 (material i).message.size) (BitVec.ofNat 64 e.packet.bytes) := by
  obtain ⟨flag,message,cap⟩ := Layout.encoder_words v (selected i) count
  obtain ⟨a,b,c,d,f⟩ := abi
  have skip : 0#64 ≠ 2#64 := by decide
  refine ⟨?_,fun h => (skip h).elim,fun _ => ?_,?_,
    ?_,fun h => (skip h).elim,fun _ => ?_,?_,
    ?_,fun h => (skip h).elim,fun _ => ?_,?_⟩
  · rw [a]; exact outside v arch ptr flag
  · rw [d]; exact outside v arch ptr message
  · rw [f]; exact outside v arch ptr cap
  · rw [a]; exact access.read _ flag
  · rw [d]; exact access.read _ message
  · rw [f]; exact access.read _ cap
  · rw [a]; exact data.flag
  · rw [d]; exact data.message.count
  · rw [f]; exact data.capacity

end Discv5.SendMessage.ARM64
