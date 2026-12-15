import ImportedProofs.Discv5ENRDecode.RISCV64.SuffixBytes

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

theorem BeforeHeader.finish {p : Discv5.StoreBE.RISCV64.Placement}
    (stage : BeforeHeader linked s t u input rows record)
    (g : HeaderCall.Mapping layout ram p linked start s)
    (moves : ScratchMoves layout ram linked start s input placement)
    (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) (small : input.bytes.size ≤ 300)
    (required : RequiredRecord input.bytes rows record key)
    (pre body post : List (Option (PeerWrite layout ram)))
    (hp : pre.length = (Discv5.RLPHeader.RISCV64.callTrace m (headerAddress linked)).length)
    (hq : body.length = 3) (hr : post.length = 7 * contentSize input.bytes rows + 2) :
    ∃ first mid out v, HeaderCall.Receipt layout ram p linked m pre first ∧
      NativeLocal layout ram linked first body (suffixPlan linked).obs mid ∧
      MoveRun layout ram linked (wireAddr s input (contentStart rows))
        (scratchPtr s (suffixSlot input.bytes rows)) (contentSize input.bytes rows) mid post out ∧
      Live layout ram start s out v ∧ Signed linked s t v input rows record := by
  obtain ⟨first, returned, header, live, effect⟩ := g.execute env here stage.state stage.args small hp
  obtain ⟨hw, after⟩ := effect.resume env stage.state stage.args live.perms
  obtain ⟨path, state, mem, args⟩ := after.enter env.buffers env.enough parsed shape small
  obtain ⟨mid, localRun, entered⟩ := LocalRun.scheduled path env.platform live hq
  have space := suffix_space (rows := rows) small
  have low : 72 ≤ suffixSlot input.bytes rows := Nat.le_add_right _ _
  obtain ⟨out, final, move, finish, st, _, copied, endPtr, bytes⟩ :=
    moves.run env entered state args (content_extent parsed shape).le space (by omega) hr
  have sw : ScratchWrite s returned final (suffixSlot input.bytes rows) (contentSize input.bytes rows) := by
    intro x outside
    rw [copied.mem, moved_outside _ outside, mem]
  have fit := space.trans (show 376 ≤ 480 by decide)
  refine ⟨first, mid, out, final, header, localRun, move, finish, st,
    stage.frame.trans ((hw.frame env.buffers env.enough (by decide)).trans
      (sw.frame env.buffers env.enough fit)), ?_, ?_, ?_, ?_,
    after.rebuilt env.buffers env.enough parsed shape small required sw bytes⟩
  · rw [copied.pc, resumePC, callPC, BitVec.add_assoc]; rfl
  · simpa only [suffixSlot, signedSize, Nat.add_assoc] using endPtr
  · rw [sw.id env.buffers env.enough fit, hw.id env.buffers env.enough (by decide), stage.id]
  · rw [sw.earlier env.buffers env.enough fit (j := 8) (n := 64) low,
      hw.earlier env.buffers env.enough (by decide) (j := 8) (n := 64) (by decide), stage.signature]

end Discv5.ENRDecode.RISCV64
