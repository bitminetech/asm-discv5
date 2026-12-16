import ImportedProofs.Discv5SendMessage.RISCV64Fields
import ImportedProofs.Discv5SendMessage.Loans
import Equal.Discv5PacketEncodeRISCV64

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.Bucket.RISCV64 (stackPointer)

set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

def EncoderArgs (s : Machine) (e : PacketEncode.Layout) : Prop :=
  s.regs.get? .x10 = some e.head ∧
  s.regs.get? .x11 = some e.dest ∧
  s.regs.get? .x12 = some e.key ∧
  s.regs.get? .x13 = some e.message.base ∧
  s.regs.get? .x14 = some e.packet.base

structure ReadAccess (p : Placement) (s : Machine) (l : Layout) : Prop where
  distinct : ∀ x y, l.scratch.Contains x → l.stack.Contains y → p.physical x ≠ p.physical y
  start : ∀ a, Layout.WordIn l.scratch a → a.toNat % 8 = 0 →
    ∀ t, PacketEncode.RISCV64.Frame p s t → PacketEncode.RISCV64.WordRead p t a
  later : ∀ a, Layout.WordIn l.scratch a → a.toNat % 8 = 0 →
    ∀ t, PacketEncode.RISCV64.Frame p s t → ∀ u, PacketEncode.RISCV64.Routing t u → PacketEncode.RISCV64.WordRead p u a

theorem outside (v : l.Valid i) (arch : l.isa = .riscv64) (ptr : stackPointer s = l.childSP)
    (access : ReadAccess p s l)
    {addr : Address} (word : Layout.WordIn l.scratch addr) :
    PacketEncode.RISCV64.OutsideStack p s addr := by
  have fits : 2464 ≤ l.frame.depth := by
    simp [Layout.frame,PacketEncode.Frame.depth,arch]
  intro k fit
  rintro ⟨a,member,same⟩
  change (Region.mk (stackPointer s-2464#64) 2464).Contains a at member
  rw [ptr] at member
  exact access.distinct _ _ (word k fit) ((Layout.child_stack v fits).2 a member) same

theorem guard_alignment (v : l.Valid i) (count : Word) :
    let e := l.encoder (selected i) count
    (e.head+32#64).toNat % 8 = 0 ∧ (e.message.base+16#64).toNat % 8 = 0 ∧
      e.packet.base.toNat % 8 = 0 := by
  have add (a : Address) (b : Address) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
      (a+b).toNat % 8 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,ha,hb]
  have ok := Layout.packet_valid v count
  exact ⟨add _ _ ok.header.2 (by decide),add _ _ ok.message.2 (by decide),ok.packet.2⟩

theorem encoder_guard (v : l.Valid i) (arch : l.isa = .riscv64) (ptr : stackPointer s = l.childSP)
    (access : ReadAccess p s l) {count : Word}
    (abi : EncoderArgs s (l.encoder (selected i) count))
    (data : PacketEncode.Arguments (ramView p s) (l.encoder (selected i) count) (packet i (material i))) :
    let e := l.encoder (selected i) count
    PacketEncode.RISCV64.GuardInputs p s e.head e.dest e.key e.message.base e.packet.base 0#64 e.recordCount
      (BitVec.ofNat 64 (material i).message.size) (BitVec.ofNat 64 e.packet.bytes) := by
  obtain ⟨flag,message,cap⟩ := Layout.encoder_words v (selected i) count
  obtain ⟨a,b,c,d,f⟩ := abi
  have skip : 0#64 ≠ 2#64 := by decide
  obtain ⟨fa,ma,ca⟩ := guard_alignment v count
  refine ⟨a,b,c,d,f,outside v arch ptr access flag,fun h => (skip h).elim,
    fun _ => outside v arch ptr access message,outside v arch ptr access cap,
    access.start _ flag fa,fun h => (skip h).elim,fun _ => access.later _ message ma,
    access.later _ cap ca,?_,fun h => (skip h).elim,fun _ => ?_,?_⟩
  · rw [← view_word]; exact data.flag
  · rw [← view_word]; exact data.message.count
  · rw [← view_word]; exact data.capacity

end Discv5.SendMessage.RISCV64
