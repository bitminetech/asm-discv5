import ImportedProofs.Discv5ENRDecode.X86PairWalk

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

noncomputable def scanEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) :=
  (blockEvents base .at256 {r12 := outputBase s, rsp := localBase s}).map ScanEvent.scalar ++
    walkEvents base layout s off wire rows 3 0 none

theorem SequenceReady.scan (r : SequenceReady s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 256#64) (wf : WellFormed rows wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) :
    ∃ u result, ScanPath base layout a t u 1400000 (scanEvents base layout s off wire rows) ∧
      ScanState s u a off wire rows ∧
      PairWalk s off wire rows 3 0 0 none (scanMemory s t.mem t.regs.rax) u.mem result ∧
      u.rip = if result then base + 929#64 else base + 1158#64 := by
  have run := r.run ctx.table (ctx.output.write 72 8 (by decide))
  have first := ScanPath.parent (limit := 16) ⟨run.replay (b := .at256) pc img.parent ctx.mapping.code,
    by count_steps⟩
  have state := r.init ctx.mapping.toCountRights ctx.table ctx.input ctx.output
  have mem := init_memory r.regs
  have c : Cursor base s (initPairs t) off wire 3 0 0 none := by
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · simp only [initPairs, writeImmediate, setImmediate, storeWord, pc, BitVec.add_assoc]; rfl
    · rw [pairCount, mem, scan_zero.2.1]; rfl
    · rw [mem]; exact scan_zero.1
    · rw [mem]; exact scan_zero.2.2
  obtain ⟨u, result, last, final, walk, done⟩ := c.walk state ctx (img.after ctx first) wf parsed
  have firstEq : parentTrace Block.at256.ops t =
      blockEvents base .at256 {r12 := outputBase s, rsp := localBase s} :=
    trace256 r.regs.live rfl pc r.regs.output r.regs.stack
  rw [firstEq] at first
  rw [mem] at walk
  exact ⟨u, result, (first.trans last).relax (by have := r.table.bound; omega), final, walk, done⟩

theorem PairWalk.reject_early {m last : Mem} {result : Bool}
    (walk : PairWalk s off wire rows i n flags prev m last result)
    (inside : i < rows.size) (invalid : ¬Admits wire rows prev i n) : result = false := by
  cases walk with
  | endRows => omega
  | invalid => rfl
  | step _ ok => exact False.elim (invalid ok)

end Discv5.ENRDecode.X86_64
