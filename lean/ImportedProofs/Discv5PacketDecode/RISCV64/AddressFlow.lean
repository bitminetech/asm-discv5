import ImportedProofs.Discv5PacketDecode.RISCV64.NativeRun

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

/-- A local dependency check for memory addresses. The control path is
certified independently. In particular, loads never create a public address. -/
abbrev Known := Reg → Bool

def Matches (available : Known) (s t : CPU) : Prop :=
  ∀ r, available r = true → s.reg r = t.reg r

def change (available : Known) (d : Reg) (bit : Bool) : Known :=
  fun r => if r = d then bit else available r

def update (a : Known) : Op → Known
  | .add d x y => change a d (a x && a y)
  | .addi d x _ => change a d (a x)
  | .auipc d _ => change a d true
  | .slli d .. | .or d .. | .load _ d .. => change a d false
  | .store .. | .branch .. | .jump .. | .ret => a
  | _ => fun _ => false

def addressOK (a : Known) : Op → Bool
  | .load _ _ base _ | .store _ _ base _ => a base
  | _ => true

variable {a : Known}

theorem Matches.put {d : Reg} {x y : Addr} {bit : Bool} (h : Matches a s t)
    (value : bit = true → x = y) (w : Nat) :
    Matches (change a d bit) ((s.advance w).put d x) ((t.advance w).put d y) := by
  intro r hit
  unfold change at hit
  simp only [reg_put, reg_advance]
  by_cases dest : r = d
  · rw [if_pos dest] at hit
    simp only [if_pos dest, value hit]
  · rw [if_neg dest] at hit
    simp only [if_neg dest, h r hit]

theorem Matches.step (h : Matches a s t) (pc : s.pc = t.pc) (op : Op) (width : Nat) :
    Matches (update a op) ((⟨op, width⟩ : Instruction).step s)
      ((⟨op, width⟩ : Instruction).step t) := by
  cases op
  case add =>
    apply h.put
    intro ok
    obtain ⟨left,right⟩ := Bool.and_eq_true _ _ |>.mp ok
    rw [h _ left, h _ right]
  case addi =>
    apply h.put
    intro ok
    rw [h _ ok]
  case auipc => apply h.put; intro; rw [pc]
  case slli | or | load => apply h.put; intro hit; contradiction
  case store | jump | ret => exact h
  case branch =>
    simp only [Instruction.step]
    split <;> split <;> exact h
  all_goals intro _ ok; exact Bool.noConfusion (show false = true from ok)

theorem Matches.accesses (h : Matches a s t) (op : Op) (ok : addressOK a op = true) :
    op.accesses s = op.accesses t := by
  cases op <;> try rfl
  all_goals simp only [addressOK] at ok; simp only [Crypto.RISCV64.Op.accesses, h _ ok]

def checked : Known → List Site → Bool
  | _, [] => true
  | a, site :: tail =>
    match scalarOp site.instr with
    | none => false
    | some op => addressOK a op && checked (update a op) tail

theorem address_flow {u v : CPU} (left : LogicalLocalPath linked (linkedAddress linked) s sites' u)
    (right : LogicalLocalPath linked (linkedAddress linked) t sites' v)
    (same : Matches a s t) (ok : checked a sites' = true) :
    wrapperObservations s sites' = wrapperObservations t sites' := by
  induction left generalizing a t with
  | nil => rfl
  | @cons s out site tail op first rest ih =>
    cases right with
    | @cons _ _ _ _ op' second more =>
      have pc := first.atPC.trans second.atPC.symm
      have eq := Option.some.inj (first.projection.symm.trans second.projection)
      subst op'
      rw [checked, first.projection] at ok
      obtain ⟨hit, later⟩ := Bool.and_eq_true _ _ |>.mp ok
      rw [wrapperObservations, wrapperObservations, first.projection]
      simp only [pc, same.accesses op hit, ih more (same.step pc _ _) later]

end Discv5.PacketDecode.RISCV64
