import ImportedProofs.Discv5ENRDecode.X86ContentOps

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

def sizeOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (baseAddress .rsp 40)), 5⟩,
   ⟨.mov .q (.reg .r15) (.mem (baseAddress .rcx 8)), 4⟩,
   ⟨.bin .add .q (.reg .r15) (.imm 64), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (baseAddress .r14 8)), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.mem (baseAddress .r14 16#64)), 4⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩]

theorem ScanState.compute_size (r : ScanState s t a off wire rows)
    (g : TableRights s a) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (small : wire.size ≤ 300) :
    Run a t sizeOps (sizeComputed t) ∧
    (sizeComputed t).regs.get .r15 = BitVec.ofNat 64 (contentStart rows) ∧
    (sizeComputed t).regs.get .rax = BitVec.ofNat 64 (contentSize wire rows) := by
  obtain ⟨first, sig⟩ := r.signature_offset g .r15 shape.2.1.1
  have plus := run_afterSignature a _ first.live
  have root := run_load a (startLoaded t) .rax .r14 8 4 plus.live (by
    change DataPermitted a ⟨false, t.regs.get .r14 + 8#64, 8⟩
    rw [r.root, rootAddress, BitVec.add_assoc]; exact g.read 32 (by decide))
  have endOp := run_addRootLength a _ root.live (by
    change DataPermitted a ⟨false, t.regs.get .r14 + 16#64, 8⟩
    rw [r.root, rootAddress, BitVec.add_assoc]; exact g.read 40 (by decide))
  have sub := run_sub a _ .rax .r15 endOp.live
  have start : (endLoaded t).regs.get .r15 = BitVec.ofNat 64 (contentStart rows) := by
    change (offsetOfSignature t .r15).regs.get .r15 + 64#64 = _
    rw [sig, contentStart, BitVec.ofNat_add]
  have rootRow := r.table.row 0 (by have := shape.2.1.1; omega)
  have finish : (endLoaded t).regs.get .rax = BitVec.ofNat 64 wire.size := by
    change t.mem.readSize .q (t.regs.get .r14 + 8#64) + t.mem.readSize .q (t.regs.get .r14 + 16#64) = _
    have ptr : t.regs.get .r14 = rowPtr s 0 := r.root
    rw [ptr, rootRow.offset, rootRow.length, ← BitVec.ofNat_add, decodedRootExtent parsed]
  refine ⟨first.append (plus.append (root.append (endOp.append sub))), start, ?_⟩
  change (endLoaded t).regs.get .rax - (endLoaded t).regs.get .r15 = _
  rw [start, finish, contentSize]
  have fit := content_fits parsed shape
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Discv5.ENRDecode.X86_64
