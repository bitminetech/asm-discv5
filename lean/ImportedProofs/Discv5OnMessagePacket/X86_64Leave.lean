import ImportedProofs.Discv5OnMessagePacket.Saves
import Proofs.Discv5OnMessagePacketX86_64Saved
import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (pop_effect return_effect immediate_add offset_in)
open Discv5.NodeAdd.X86_64 (Access continuation spillRegister spillAddress spill_one_less
  Nonvolatile platformState)

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

structure ExitHost (initial : Cpu) : Prop where
  canonicalLink : canonical (continuation initial) = true

private theorem from_view {m n : Mem} {q : Address}
    (eq : (byteView m).read8 q = (byteView n).read8 q) : m.read q = n.read q := eq

theorem leave_packet {initial s : Cpu} {l : Layout} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64) (origin : initial.regs.rsp = l.sp)
    (entry : SaveEntry initial)
    (pc : Cursor initial 49 s) (sp : s.regs.rsp = resumeSP l)
    (keep : SameBytes (byteView (frameState initial).mem) (byteView s.mem) (OnMessagePacket.saves l))
    (host : ExitHost initial) :
    ∃ t, Replay initial.rip (continuation initial) s (finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.rax = s.regs.rax ∧ Nonvolatile initial t ∧
      platformState t = platformState s := by
  have top : (stack initial).base = resumeSP l := by
    rw [stack,origin,resumeSP,saveDepth,arch]
  have fit : initial.regs.rsp.toNat + 8 ≤ 2^64 := by
    rw [origin]
    have h := valid.stackTop
    rw [Layout.linkBytes,PacketEncode.Frame.linkSize,arch] at h
    exact h
  have inside (q : Address) (hit : (stack initial).Contains q) : (OnMessagePacket.saves l).Contains q := by
    change _ ≤ q.toNat ∧ q.toNat < (stack initial).base.toNat + 56 at hit
    rw [top] at hit
    change (resumeSP l).toNat ≤ q.toNat ∧ q.toNat < (resumeSP l).toNat + (saveDepth l + l.linkBytes)
    have bytes : saveDepth l = 56 := by rw [saveDepth,arch]
    omega
  have link (k : Nat) (hk : k < 8) : (OnMessagePacket.saves l).Contains (initial.regs.rsp + BitVec.ofNat 64 k) := by
    have room := entry.stackLower
    have spNat : (resumeSP l).toNat = initial.regs.rsp.toNat - 56 := by
      rw [← top]
      exact BitVec.toNat_sub_of_le room
    have qNat : (initial.regs.rsp + BitVec.ofNat 64 k).toNat = initial.regs.rsp.toNat + k := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [OnMessagePacket.saves,saveDepth,arch,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
    change (resumeSP l).toNat ≤ _ ∧ _ < (resumeSP l).toNat + 64
    omega
  obtain ⟨words,ret⟩ := saved_after (m := s.mem) entry
    (fun q h => from_view (keep.byte q (inside q h)))
    (fun k hk => from_view (keep.byte _ (link k hk))) fit
  rw [← top] at sp
  exact finish entry pc sp words host.canonicalLink ret

end Discv5.OnMessagePacket.X86_64
