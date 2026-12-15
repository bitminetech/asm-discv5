import ImportedProofs.Discv5ENRDecode.RISCV64.ContentEntry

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

theorem ScratchMoves.run (g : ScratchMoves layout ram linked start s input placement)
    (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (st : ScanState linked s input rows u)
    (args : MoveArgs linked site (wireAddr s input j) (scratchPtr s slotIndex) n u)
    (fit : j + n ≤ input.bytes.size) (space : slotIndex + n ≤ 376) (low : 8 ≤ slotIndex)
    (time : peers.length = 7 * n + 2) :
    ∃ out v, MoveRun layout ram linked (wireAddr s input j) (scratchPtr s slotIndex) n m peers out ∧
      Live layout ram start s out v ∧ ScanState linked s input rows v ∧
      AuthFrame s u v ∧ MoveEffect linked site (wireAddr s input j) (scratchPtr s slotIndex) n u v ∧
      v.reg 10 = scratchPtr s (slotIndex + n) ∧
      octets v.mem (scratchPtr s slotIndex) n = (List.range n).map (fun i => input.bytes.data[j + i]!) := by
  have grant := g.move env here st.frozen args fit space low
  obtain ⟨out, v, run, live, effect⟩ := move_schedule args grant env.platform here time
  obtain ⟨frame, reads⟩ := effect.scratch env.buffers env.enough (space.trans (by decide))
  refine ⟨out, v, run, live, frame.restore env.buffers env.enough st env.entry live.perms reads
    (effect.cursor st.reading.cursor), frame, effect, ?_, effect.wire_bytes st.wire fit args.destination⟩
  rw [run.end_pointer args here.view live.view, scratchPtr, scratchPtr, BitVec.add_assoc, BitVec.ofNat_add]

theorem MoveEffect.output_bytes (e : MoveEffect linked site src (scratchPtr s slotIndex) n u v)
    (b : Buffers s input size) (enough : 10240 ≤ size) (fit : slotIndex + n ≤ 480) :
    octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32 := by
  apply List.map_congr_left
  intro i hi
  have inside := caller_region_contains_offset _ b.output.valid i
    (show i < 3208 from (List.mem_range.mp hi).trans_le (by decide))
  have cell : v.mem.cells (s.reg 12 + BitVec.ofNat 64 i) = u.mem.cells (s.reg 12 + BitVec.ofNat 64 i) := by
    rw [e.mem]
    exact moved_outside _ (fun hit => b.scratchOutput _ ⟨b.work_inside enough fit _ hit,inside⟩)
  rw [read8_of_cell _ cell]

theorem HashCall.Identified.row {init : Memory} (id : HashCall.Identified linked s v t input rows record key)
    (result : ScanResult s v input rows init record key)
    (b : Buffers s input size) (enough : 10240 ≤ size) : signatureRow s t.mem = rowBase s 1 := by
  rw [id.frame.row b enough, id.count, counted, b.row_word _ _ (by decide), result.signature]

def signPlan (linked : LinkedImage) (s : CPU) := plan876 linked s +++ jalPlan linked 894
def headerPlan (linked : LinkedImage) (s : CPU) := plan898 linked s +++ jalPlan linked 934

structure BeforeHeader (linked : LinkedImage) (s u v : CPU) (input : ByteList) (rows : Array Record)
    (record : Enr) : Prop where
  state : ScanState linked s input rows v
  frame : AuthFrame s u v
  args : HeaderArgs linked s input rows v
  id : octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32
  signature : octets v.mem (scratchPtr s 8) 64 = record.signature.data.toList

theorem ScratchMoves.signature (g : ScratchMoves layout ram linked start s input placement)
    (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (st : ScanState linked s input rows u)
    (pc : u.pc = linkedAddress linked + 876#64) (row : signatureRow s u.mem = rowBase s 1)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) (required : RequiredRecord input.bytes rows record key)
    (pre body post : List (Option (PeerWrite layout ram))) (p : pre.length = 6)
    (q : body.length = 450) (r : post.length = 11) :
    ∃ first mid out v, NativeLocal layout ram linked m pre (signPlan linked s).obs first ∧
      MoveRun layout ram linked (wireAddr s input (sigOffset rows)) (scratchPtr s 8) 64 first body mid ∧
      NativeLocal layout ram linked mid post (headerPlan linked s).obs out ∧
      Live layout ram start s out v ∧ BeforeHeader linked s u v input rows record := by
  obtain ⟨path, state, mem, args⟩ := st.signed_entry env.buffers env.enough pc row parsed shape
  obtain ⟨first, prefixRun, entered⟩ := LocalRun.scheduled path env.platform here p
  obtain ⟨mid, returned, run, live, after, frame, effect, _, bytes⟩ := g.run env entered state args
    (content_fits parsed shape) (by decide) (by decide) q
  have keep₁ : AuthFrame s u (signedEntry linked u) := by intro a _ _ _; rw [mem]
  have kept := keep₁.trans frame
  have resume : returned.pc = linkedAddress linked + 898#64 := by
    rw [effect.pc, resumePC, callPC, BitVec.add_assoc]; rfl
  obtain ⟨last, endState, finalMem, grant⟩ := after.header_entry resume
    ((kept.row env.buffers env.enough).trans row) parsed shape
  obtain ⟨out, tailRun, finish⟩ := LocalRun.scheduled last env.platform live r
  have keep₂ : AuthFrame s returned (headerEntry linked returned) := by intro a _ _ _; rw [finalMem]
  refine ⟨first, mid, out, _, prefixRun, run, tailRun, finish, endState, kept.trans keep₂, grant, ?_, ?_⟩
  · rw [finalMem, effect.output_bytes env.buffers env.enough (by decide), mem]
  · rw [finalMem, bytes, required.signature, ← row_bytes (decode_rowsWithin parsed 1 shape.2.1.1),
      rowBytes, shape.2.1.2.2]
    rfl

end Discv5.ENRDecode.RISCV64
