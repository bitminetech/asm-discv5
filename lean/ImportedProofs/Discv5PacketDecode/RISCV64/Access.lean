import ImportedProofs.Discv5PacketDecode.RISCV64.NativeFrame
import ImportedProofs.Discv5PacketDecode.RISCV64.WrapperSafety

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

variable {trace : List Observation} {more : List instruction} {u : CPU}

open Discv5.Copy.RISCV64 (input output codeRegion)

def CopySafe (linked : LinkedImage) (initial : CPU) (packet : ByteList) (src dst : Addr) (n : Nat) :=
  let loan := scope linked initial packet.size
  let events := publicTrace (copyAddress linked) n dst src
  (∀ e ∈ events, ∀ g ∈ e.granules, ∀ i < g.2, loan.shared (g.1 + BitVec.ofNat 64 i)) ∧
  (∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.read, loan.protected a) ∧
  (∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.write, loan.exclusive a)

theorem copy_safe {src dst : Addr} {n k : Nat}
    (space : CopySpace linked initial packet src dst n)
    (args : s.reg 11 = src ∧ s.reg 10 = dst ∧ (s.reg 12).toNat = n)
    (audit : CopyAudit layout ordinary linked (enteredState linked k s) m final peers) :
    CopySafe linked initial packet src dst n := by
  obtain ⟨p, last, grant, view, call, _⟩ := audit
  have source := (entered_reg linked k s 11 (by decide)).trans args.1
  have dest := (entered_reg linked k s 10 (by decide)).trans args.2.1
  have size := (congrArg BitVec.toNat (entered_reg linked k s 12 (by decide))).trans args.2.2
  have entry := grant.entry
  rw [copy_profile] at entry
  rw [source, dest, size] at call
  obtain ⟨fetch, read, write, _⟩ := _root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry call
  obtain ⟨inp, out⟩ := copy_spans view source dest size
  refine ⟨?_, ?_, ?_⟩
  · exact fun e h g mem i lt => .inr (.inr (.inr (.inr (.inr (.inl ((fetch e h g mem).1 i lt))))))
  · intro a hit
    apply space.source
    rw [← inp]; exact (read a hit).1
  · intro a hit
    apply space.target
    rw [← out]; exact (write a hit).1

def LoadSafe (linked : LinkedImage) (initial : CPU) (packet : ByteList) (src : Addr) :=
  let loan := scope linked initial packet.size
  ∀ e ∈ Discv5.LoadBE.RISCV64.callTrace (loadBEAddress linked) src 8,
    loan.shared e.pc ∧ (∀ g ∈ e.granules, ∀ i < g.2, loan.shared (g.1 + BitVec.ofNat 64 i)) ∧
    (∀ a, e.data = some a → loan.protected a)

def JumpSafe (linked : LinkedImage) (initial : CPU) (packet : ByteList) (k : Nat) :=
  ∀ a ∈ fetchGranules (callPC linked k) 4, CallAccess (scope linked initial packet.size) (memoryEvent a)

theorem Edge.jump {k : Nat} (ctx : Context layout ordinary placement linked initial packet node start)
    (edge : Edge layout ordinary linked k s m last peer) :
    JumpSafe linked initial packet k := by
  have pos := edge.choose_spec.2.1
  unfold JumpSafe
  rw [← pos]; exact edge.safe ctx.env

def Safe (linked : LinkedImage) (initial : CPU) (packet : ByteList) : Observation → Prop
  | .wrapper _ events => ∀ a ∈ events, CallAccess (scope linked initial packet.size) (memoryEvent a)
  | .copy k src dst n => JumpSafe linked initial packet k ∧ CopySafe linked initial packet src dst n
  | .cipher groups => JumpSafe linked initial packet ctrSite ∧
      ∀ group ∈ groups, ∀ a ∈ group, CallAccess (scope linked initial packet.size) (memoryEvent a)
  | .load src => JumpSafe linked initial packet loadBESite ∧ LoadSafe linked initial packet src

theorem Evidence.safe {event : Observation} (ctx : Context layout ordinary placement linked initial packet node start)
    (e : Evidence plan linked initial packet tick m s event final t) :
    Safe linked initial packet event := by
  cases e with
  | wrapper logical ran => exact ctx.env.local_safe ran
  | copy _ space args edge _ audit _ => exact ⟨edge.jump ctx, copy_safe space args audit⟩
  | cipher regs edge _ _ access =>
    exact ⟨edge.jump ctx, fun g h a hit => ctr_safe ctx.entry regs (access g h a hit)⟩
  | load _ edge _ grant =>
    refine ⟨edge.jump ctx, ?_⟩
    intro e member
    obtain ⟨pos, fetch, read⟩ := grant e member
    refine ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl pos)))))), ?_, ?_⟩
    · exact fun g h i lt => .inr (.inr (.inr (.inr (.inr (.inr (.inl (fetch g h i lt).1))))))
    · exact fun a addr => (ctx.env.observed a).mp (read a addr).2

theorem Run.safe {finish : Nat} (ctx : Context layout ordinary placement linked initial packet node start)
    (run : Run plan linked initial packet tick m s trace finish final t) :
    ∀ event ∈ trace, Safe linked initial packet event := by
  induction run with
  | single step =>
    intro event h
    obtain rfl := List.mem_singleton.mp h
    exact step.evidence.safe ctx
  | join _ _ left right =>
    intro event h
    exact (List.mem_append.mp h).elim (left event) (right event)

end Discv5.PacketDecode.RISCV64
