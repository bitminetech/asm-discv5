import ImportedProofs.Discv5ENRDecode.RISCV64.ScratchCopy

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

theorem Cursor.at876 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at876.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept876 linked u r ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at898 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at898.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept898 linked u r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan876 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨5, (fetchGranules (linkedAddress linked + 876#64) 2 ++ [.read (frameBase s + 120#64) .double]) ++
    (fetchGranules (linkedAddress linked + 878#64) 4 ++ [.read (rowBase s 1 + 8#64) .double]) ++
    fetchGranules (linkedAddress linked + 882#64) 4 ++
    fetchGranules (linkedAddress linked + 886#64) 4 ++
    fetchGranules (linkedAddress linked + 890#64) 4⟩

def plan898 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨10, (fetchGranules (linkedAddress linked + 898#64) 2 ++ [.read (frameBase s + 120#64) .double]) ++
    (fetchGranules (linkedAddress linked + 900#64) 4 ++ [.read (rowBase s 1 + 8#64) .double]) ++
    fetchGranules (linkedAddress linked + 904#64) 4 ++
    (fetchGranules (linkedAddress linked + 908#64) 4 ++ [.read (rowBase s 0 + 8#64) .double]) ++
    (fetchGranules (linkedAddress linked + 912#64) 4 ++ [.read (rowBase s 0 + 16#64) .double]) ++
    fetchGranules (linkedAddress linked + 916#64) 4 ++
    fetchGranules (linkedAddress linked + 920#64) 4 ++
    fetchGranules (linkedAddress linked + 924#64) 4 ++
    fetchGranules (linkedAddress linked + 928#64) 2 ++
    fetchGranules (linkedAddress linked + 930#64) 4⟩


theorem ScanState.copy_scratch (st : ScanState linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (member : MoveSite site) (pc : u.pc = callPC linked site)
    (fit : j + n ≤ input.bytes.size) (space : slotIndex + n ≤ 376)
    (ptr : u.reg 10 = scratchPtr s slotIndex) (fromPtr : u.reg 11 = wireAddr s input j)
    (len : u.reg 12 = BitVec.ofNat 64 n) :
    let child := callState linked site u
    Follows linked u (jalPlan linked site) child ∧ ScanState linked s input rows child ∧
      MoveArgs linked site (wireAddr s input j) (scratchPtr s slotIndex) n child := by
  obtain ⟨atSite, destEq, _, _⟩ := member.binding linked
  obtain ⟨dest, link, k, mem⟩ := call_state linked site u
  have passed := st.reading.call site
  refine ⟨(call_run st.reading.image atSite pc).1, st.same passed mem, member, dest.trans destEq,
    link, ?_, (k 11 (by decide)).trans fromPtr, (k 10 (by decide)).trans ptr, (k 12 (by decide)).trans len,
    by omega, b.wire_range fit, regionSlice_valid _ slotIndex n b.scratch.valid (by change _ ≤ size; omega), ?_⟩
  · change ((callState linked site _).reg 2#5).toNat % 16 = 0
    rw [passed.cursor.stack]; exact b.frame_aligned
  · intro a hit out
    obtain ⟨_, _, _, inside⟩ := b.inputLayout
    exact b.inputScratch a ⟨regionSlice_inside _ (input.offset + j) n b.record.valid
      (by change _ ≤ input.size; omega) a hit, b.work_inside enough (space.trans (by decide)) a out⟩

def sigOffset (rows : Array Record) := (recordAt rows 1).offset
def contentStart (rows : Array Record) := sigOffset rows + 64
def contentSize (wire : ByteArray) (rows : Array Record) := wire.size - contentStart rows

theorem content_fits (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) : contentStart rows ≤ input.bytes.size := by
  have fit := decode_rowsWithin parsed 1 shape.2.1.1
  rw [shape.2.1.2.2] at fit
  exact fit

def signedEntry (linked : LinkedImage) (u : CPU) := callState linked 894 (Block.at876.out linked u)

theorem ScanState.signed_entry (st : ScanState linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (pc : u.pc = linkedAddress linked + 876#64) (row : signatureRow s u.mem = rowBase s 1)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) :
    let child := signedEntry linked u
    Follows linked u (plan876 linked s +++ jalPlan linked 894) child ∧
      ScanState linked s input rows child ∧ child.mem = u.mem ∧
      MoveArgs linked 894 (wireAddr s input (sigOffset rows)) (scratchPtr s 8) 64 child := by
  have r := st.reading
  have hit := shape.2.1.1
  unfold signatureRow at row
  have run := ready876 r.image pc
    (by rw [r.cursor.stack]; exact st.locals 120 (by decide) (by decide))
    (by rw [r.cursor.stack, row]; exact r.data.field hit 8 (by decide) (by decide))
  obtain ⟨next, mem, _, ptr, src, len, _⟩ := values876 linked u
  have path : Follows linked u (plan876 linked s) (Block.at876.out linked u) := by
    apply run.follows rfl
    rw [trace876, pc, r.cursor.stack, row]; simp [plan876, BitVec.add_assoc]
  have rd := r.next run (r.cursor.at876 linked) mem
  have atCall : (Block.at876.out linked u).pc = callPC linked 894 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  have fromPtr : (Block.at876.out linked u).reg 11 = wireAddr s input (sigOffset rows) := by
    apply src.trans
    rw [r.cursor.payload, r.cursor.stack, row, r.data.offset hit, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  obtain ⟨last, child, args⟩ := (st.same rd mem).copy_scratch b enough (.inr (.inr (.inr (.inl rfl))))
    atCall (j := sigOffset rows) (slotIndex := 8) (n := 64) (content_fits parsed shape) (by decide)
    (ptr.trans (by rw [r.cursor.scratch]; rfl)) fromPtr len
  exact ⟨path.thenPath last, child, (call_state linked 894 _).2.2.2.trans mem, args⟩

end Discv5.ENRDecode.RISCV64
