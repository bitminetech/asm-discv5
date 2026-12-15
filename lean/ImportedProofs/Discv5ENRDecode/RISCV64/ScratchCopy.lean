import ImportedProofs.Discv5ENRDecode.RISCV64.HashID
import ImportedProofs.Discv5ENRDecode.RISCV64.SignedBlocks
import ImportedProofs.Discv5ENRDecode.PairRowBounds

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

def scratchPtr (s : CPU) (d : Nat) := s.reg 11 + BitVec.ofNat 64 d

theorem MoveRun.end_pointer (run : MoveRun layout ram linked src dst n m peers out)
    (args : MoveArgs linked site src dst n u) (before : VirtualState layout m u)
    (after : VirtualState layout out v) : v.reg 10 = dst + BitVec.ofNat 64 n := by
  obtain ⟨p, serial, entry, _, _, _, call, _, _, finish, _⟩ := run
  have last := (_root_.RISCV64.discv5_copy.equal.reference _ _ _ _ _ entry call).2
  obtain ⟨ptr, _, size, _⟩ := args.params before
  have endReg := x10_of_view after.regs
  rw [finish, applyHistory_regs, last, ptr] at endReg
  rw [← size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (Option.some.inj endReg).symm

theorem Buffers.work_inside (b : Buffers s input size) (enough : 10240 ≤ size)
    (fit : slotIndex + n ≤ 480) : ∀ p, (Region.mk (scratchPtr s slotIndex) n).Contains p →
      (scratchBuffer s size).Contains p :=
  regionSlice_inside _ slotIndex n b.scratch.valid (by change _ ≤ size; omega)

structure ScratchMoves (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (start : RegisterMachine) (s : CPU) (input : ByteList) (placement : CopyLayout) : Prop where
  grant : ∀ j d n, j + n ≤ input.bytes.size → d + n ≤ 376 → 8 ≤ d →
    MoveMap layout ram placement linked (wireAddr s input j) (scratchPtr s d) n
  boundary : ∀ m, SystemRegistersAgree start m → RAMFrame ram start m →
    ∀ j d n, j + n ≤ input.bytes.size → d + n ≤ 376 → 8 ≤ d →
    Discv5.Copy.RISCV64.LinuxBoundary placement m (codeRegion (copyAddress linked))
      ⟨wireAddr s input j,n⟩ ⟨scratchPtr s d,n⟩

theorem ScratchMoves.move (g : ScratchMoves layout ram linked start s input placement)
    (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u)
    (args : MoveArgs linked site (wireAddr s input j) (scratchPtr s slotIndex) n u)
    (fit : j + n ≤ input.bytes.size) (space : slotIndex + n ≤ 376) (low : 8 ≤ slotIndex) :
    MoveGrant layout ram placement linked site (wireAddr s input j) (scratchPtr s slotIndex) n m u := by
  refine ⟨g.grant _ _ _ fit space low, ?_, ?_, env.moveReturn site args.member,
    g.boundary m here.system here.frame _ _ _ fit space low⟩
  · intro i
    have exec := (allPerm_true_iff s.mem (·.x) _ _).mp env.moveExec i.val i.isLt
    exact (f.executable _ exec).trans (env.moveImage i)
  · intro a codeHit dataHit
    have exec := executable_byte ⟨copyAddress linked, 20⟩ env.moveExec a codeHit
    exact write_excludes_exec _ (env.buffers.scratch.writes _
      (env.buffers.work_inside env.enough (space.trans (by decide)) _ dataHit)) exec

theorem MoveEffect.scratch (e : MoveEffect linked site src (scratchPtr s slotIndex) n u v)
    (b : Buffers s input size) (enough : 10240 ≤ size) (fit : slotIndex + n ≤ 480) :
    AuthFrame s u v ∧ KeepsReads u v := by
  constructor
  · intro p _ outside _
    rw [e.mem]
    exact moved_outside p (fun hit => outside
      (regionSlice_inside _ slotIndex n (b.auth_valid enough) fit p hit))
  · intro p prior
    rw [e.mem]; exact moved_read p prior

theorem MoveEffect.wire_bytes (e : MoveEffect linked site (wireAddr s input j) dst n u v)
    (wire : Wire s u input) (fit : j + n ≤ input.bytes.size) (valid : (Region.mk dst n).Valid) :
    octets v.mem dst n = (List.range n).map (fun i => input.bytes.data[j + i]!) := by
  apply List.map_congr_left
  intro i hi
  rw [e.mem, moved_byte valid i (List.mem_range.mp hi), wire_shift,
    wire.bytes _ (by have := List.mem_range.mp hi; omega)]

end Discv5.ENRDecode.RISCV64
