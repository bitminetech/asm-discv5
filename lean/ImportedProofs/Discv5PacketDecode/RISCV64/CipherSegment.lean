import ImportedProofs.Discv5PacketDecode.RISCV64.LeafSegment
import ImportedProofs.Discv5PacketDecode.RISCV64.CtrRun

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

open Crypto.ARM64.Imported (address_reconstruct)
open Discv5.SendWhoareyou.RISCV64 (ObservedPath ctr_decoded_width)
variable {events : List (List Access)}

private theorem ctr_head (op : Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    (op.accesses s).head? = some (.fetch s.pc op.width) := by
  cases op <;> try rfl
  case core inner =>
    cases inner <;> try rfl
    case core inner =>
      cases inner <;> rfl

def InsideCtr (linked : LinkedImage) (events : List (List Access)) :=
  ∀ group ∈ events, ∀ pc width, group.head? = some (.fetch pc width) →
    ∃ r, (ctrRegion linked r).Contains pc

theorem ctr_inside {held : Addr → Prop}
    (run : CtrScheduledRun (ctrAddress linked) (noLogicalOutsideWrite held) tick s events t) :
    InsideCtr linked events := by
  induction run with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | @step tick s out r op tail fetched _ _ ih =>
    intro group present pc width eq
    rcases List.mem_cons.mp present with rfl | more
    · rw [ctr_head] at eq
      cases eq
      obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
      have extent := r.decode_extent parsed
      have size := ctr_decoded_width parsed
      let pos := (s.pc - r.address (ctrAddress linked)).toNat
      have fit : pos < (ctrRegion linked r).bytes := by
        change (s.pc - r.address (ctrAddress linked)).toNat + expected.width ≤
          Crypto.Keccak256.byteLength r.bytes at extent
        change pos < Crypto.Keccak256.byteLength r.bytes + 2
        unfold pos
        omega
      have hit := caller_region_contains_offset _ (ctr_region_valid linked r) pos fit
      have addr : (ctrRegion linked r).base + BitVec.ofNat 64 pos = s.pc := address_reconstruct _ _
      rw [addr] at hit
      exact ⟨r, hit⟩
    · exact ih group more pc width eq

theorem ctr_prefix (back : ReturnLink linked stop)
    (path : ObservedPath layout ordinary initial m peers ops final events)
    (inside : InsideCtr linked events) :
    ScopedPrefix layout ordinary stop m peers ops final := by
  induction path with
  | nil m => exact .done _
  | @cons before next out peer peers ast more events s op view retired _ _ _ _ _ frame _ _ ih =>
    obtain ⟨r, atPC⟩ := inside _ List.mem_cons_self _ _ (ctr_head op s)
    have active := active_pc (stop := stop) view (fun eq => back.ctr r (eq ▸ atPC))
    exact .retire active retired frame (ih (fun group mem => inside group (List.mem_cons_of_mem _ mem)))

theorem ctr_segment {held : Addr → Prop}
    (back : ReturnLink linked stop)
    (path : ObservedPath layout ordinary initial m (ticks plan tick events.length) ops final events)
    (run : CtrScheduledRun (ctrAddress linked) (noLogicalOutsideWrite held) tick initial events t) :
    Segment plan stop tick m ops final := by
  refine ⟨?_, path.effects⟩
  unfold ExecutionAt
  rw [path.length.2]
  exact ctr_prefix back path (ctr_inside run)

end Discv5.PacketDecode.RISCV64
