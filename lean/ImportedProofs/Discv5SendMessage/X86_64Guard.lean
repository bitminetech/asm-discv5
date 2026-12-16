import ImportedProofs.Discv5SendMessage.X86_64Fields
import ImportedProofs.Discv5SendMessage.Loans
import Equal.Discv5PacketEncodeX86_64

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline

set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {s : Cpu}

def EncoderArgs (s : Cpu) (e : PacketEncode.Layout) : Prop :=
  s.regs.rdi = e.head ∧
  s.regs.rsi = e.dest ∧
  s.regs.rdx = e.key ∧
  s.regs.rcx = e.message.base ∧
  s.regs.r8 = e.packet.base

structure ReadAccess (s : Cpu) (l : Layout) : Prop where
  code : ∀ k < PacketEncode.X86_64.extent, ¬l.stack.Contains (s.rip+BitVec.ofNat 64 k)
  canonical : ∀ k, X86.canonical (PacketEncode.X86_64.sitePC s.rip k) = true

theorem outside (v : l.Valid i) (arch : l.isa = .x86_64) (ptr : s.regs.rsp = l.childSP)
    {addr : Address} (word : Layout.WordIn l.scratch addr) :
    PacketEncode.X86_64.OutsideStack s addr := by
  have fits : 2424 ≤ l.frame.depth := by
    simp [Layout.frame,PacketEncode.Frame.depth,arch]
  unfold PacketEncode.X86_64.OutsideStack PacketEncode.X86_64.stack
  rw [ptr]
  exact Layout.scratch_away v fits word

theorem guard_scratch (v : l.Valid i) (arch : l.isa = .x86_64)
    (ptr : s.regs.rsp = l.childSP) (access : ReadAccess s l) (count : Word) :
    let e := l.encoder (selected i) count
    PacketEncode.X86_64.Scratch s.rip (PacketEncode.X86_64.stack s).base e.message.base e.packet.base := by
  have fits : 2424 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,arch]
  have child : Within ⟨(PacketEncode.X86_64.stack s).base,2424⟩ l.stack := by
    unfold PacketEncode.X86_64.stack
    rw [ptr]
    exact Layout.child_stack v fits
  have slot (off : Nat) (bound : off+8 ≤ 2424) :
      Layout.WordIn l.stack ((PacketEncode.X86_64.stack s).base+BitVec.ofNat 64 off) :=
    fun k hk => child.2 _ (Layout.word_offset child.1 (off := off) bound k hk)
  have sep {a : Address} (word : Layout.WordIn l.stack a) :
      PacketEncode.X86_64.SeparateWord s.rip a := by
    intro k hk j hj eq
    exact access.code k hk (eq.symm ▸ word j hj)
  have apart {a b : Address} (w : Layout.WordIn l.scratch a) (z : Layout.WordIn l.stack b) :
      PacketEncode.X86_64.Apart a b := by
    intro k hk j hj eq
    exact v.stackScratch _ ⟨z j hj,eq ▸ w k hk⟩
  have first := slot 2344 (by decide)
  have second := slot 2352 (by decide)
  obtain ⟨_,msg,cap⟩ := Layout.encoder_words v (selected i) count
  exact ⟨sep first,sep second,apart msg first,apart cap first,apart cap second⟩

theorem encoder_guard (v : l.Valid i) (arch : l.isa = .x86_64) (ptr : s.regs.rsp = l.childSP)
    (access : ReadAccess s l) {count : Word}
    (abi : EncoderArgs s (l.encoder (selected i) count))
    (data : PacketEncode.Arguments (byteView s.mem) (l.encoder (selected i) count) (packet i (material i))) :
    let e := l.encoder (selected i) count
    PacketEncode.X86_64.GuardInputs s 0#64 e.recordCount
      (BitVec.ofNat 64 (material i).message.size) (BitVec.ofNat 64 e.packet.bytes) := by
  obtain ⟨flag,message,cap⟩ := Layout.encoder_words v (selected i) count
  obtain ⟨a,b,c,d,f⟩ := abi
  have skip : 0#64 ≠ 2#64 := by decide
  refine ⟨?_,fun h => (skip h).elim,fun _ => ?_,?_,
    access.canonical,?_,
    ?_,fun h => (skip h).elim,fun _ => ?_,?_⟩
  · rw [a]; exact outside v arch ptr flag
  · rw [d]; exact outside v arch ptr message
  · rw [f]; exact outside v arch ptr cap
  · rw [d,f]; exact guard_scratch v arch ptr access count
  · rw [a,byteView_read64]; exact data.flag
  · rw [d,byteView_read64]; exact data.message.count
  · rw [f,byteView_read64]; exact data.capacity

end Discv5.SendMessage.X86_64
