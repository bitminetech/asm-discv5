import ImportedProofs.Discv5ENRDecode.X86TableStore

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
open Discv5.Bucket.X86_64 (read_write_word)

def rootChecked (s t : Cpu) (rows : Array Record) :=
  tested (rootReady s t rows) .r14 0 2 4 .ne 1008

structure AtRoot (s t : Cpu) (rows : Array Record) : Prop where
  regs : ParseRegisters s t
  frame : Frame s t
  table : Table s t.mem rows
  root : t.regs.get .r14 = rootAddress s
  count : t.mem.readSize .q (localBase s) = BitVec.ofNat 64 rows.size

variable {base : Val} {a : Authority} {s t : Cpu} {rows : Array Record}

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

theorem root_stored (s t : Cpu) (rows : Array Record) :
    (rootReady s t rows).mem = localWrite s t.mem 0 (BitVec.ofNat 64 rows.size) := by
  simp [localWrite, rootReady]

theorem root_registers (regs : ParseRegisters s t) (frame : Frame s t) (table : Table s t.mem rows)
    (g : TableRights s a) : AtRoot s (rootReady s t rows) rows := by
  have keep := table.local_write g (slot := 0) (by decide) (BitVec.ofNat 64 rows.size)
  rw [← root_stored] at keep
  exact ⟨⟨regs.live, regs.forward, regs.stack, regs.input, regs.scratch, regs.output⟩,
    frame.local_write regs.live rfl (by decide : 0 + 8 ≤ 56) (root_stored s t rows),
    keep, rfl, read_write_word _ _ _⟩

theorem run_root (regs : ParseRegisters s t) (table : Table s t.mem rows)
    (g : TableRights s a) (pc : t.rip = base + 118#64)
    (target : canonical (base + 1158#64) = true) :
    Run a t Block.at118.ops (rootChecked s t rows) := by
  have prepared := run_root_setup regs table g
  have read : DataPermitted a ⟨false, (rootReady s t rows).regs.get .r14 + 0, 8⟩ := by
    simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact g.read 24 (by decide)
  have jump : canonical ((rootReady s t rows).rip + 4#64 + 6#64 + 1008) = true := by
    change canonical (t.rip + 22#64 + 4#64 + 6#64 + 1008) = true
    simp only [pc, BitVec.add_assoc]
    exact target
  exact prepared.append (run_test _ _ .r14 0 2 4 .ne 1008 prepared.live read jump)

theorem check_root (regs : ParseRegisters s t) (frame : Frame s t) (table : Table s t.mem rows)
    (g : TableRights s a) (pc : t.rip = base + 118#64) (nonempty : 0 < rows.size) :
    AtRoot s (rootChecked s t rows) rows ∧
    (rootChecked s t rows).rip = if (recordAt rows 0).kind = .list then base + 150#64
      else base + 1158#64 := by
  let r := rootReady s t rows
  have saved := root_registers regs frame table g
  have kind : r.mem.readSize .q (r.regs.get .r14 + 0) =
      if (recordAt rows 0).kind = .bytes then 1#64 else 2#64 := by
    simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact (saved.table.row 0 nonempty).kind
  constructor
  · exact ⟨⟨regs.live, regs.forward, regs.stack, regs.input, regs.scratch, regs.output⟩,
      ⟨saved.frame.live, saved.frame.stack, saved.frame.link, saved.frame.saved⟩, saved.table, saved.root, saved.count⟩
  · have here : r.rip = base + 140#64 := by
      change t.rip + 22#64 = _
      rw [pc, BitVec.add_assoc]; rfl
    change (tested r .r14 0 2 4 .ne 1008).rip = _
    simp only [tested, jumped, compared, kind, cmp_ne, here, BitVec.add_assoc]
    cases (recordAt rows 0).kind <;> simp

end Discv5.ENRDecode.X86_64
