import ImportedProofs.Discv5ENRDecode.X86Iteration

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

structure Admits (wire : ByteArray) (rows : Array Record) (prev : Option Record) (i n : Nat) : Prop where
  valid : allowedKey wire (recordAt rows i) prev
  room : n < 128
  present : i + 1 < rows.size
  accepted : pairAction wire rows i ≠ .reject

open scoped Classical

noncomputable def stepEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) (i n : Nat) (prev : Option Record) :=
  let first := gateEvents base s off wire (recordAt rows i) i prev
  let both := (first ++ prepareEvents base (localBase s) n rows.size i).map ScanEvent.scalar
  if allowedKey wire (recordAt rows i) prev then
    if n < 128 ∧ i + 1 < rows.size then both ++ iterationEvents base layout s off wire rows i n
    else both
  else first.map ScanEvent.scalar

theorem Cursor.step (c : Cursor base s t off wire i n flags prev)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (wf : WellFormed rows wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (inside : i < rows.size) :
    ∃ u, ScanPath base layout a t u 4620 (stepEvents base layout s off wire rows i n prev) ∧
      ScanState s u a off wire rows ∧
      ((¬Admits wire rows prev i n ∧ u.rip = base + 1158#64) ∨
       (Admits wire rows prev i n ∧
         Cursor base s u off wire (nextIndex rows i) (n+1)
           (flags ||| (pairAction wire rows i).mask) (some (recordAt rows i)) ∧
         Iteration s off wire rows i n t.mem u.mem)) := by
  obtain ⟨_, x, initial, gateTrace, state, mem, index, branch⟩ := r.key_gate c.pc ctx.table img.parent
    ctx.mapping.code i c.index inside wf ctx.small prev c.before
  rcases branch with ⟨ok, pc, args, fit⟩ | ⟨no, bad⟩
  · have idx : (x.regs.get .r15).toNat = i := by rw [index, c.index]
    have current := img.after ctx (.parent initial)
    obtain ⟨_, y, setupRun, setupTrace, ready, test⟩ := state.prepare pc current.parent ctx.table ctx.mapping ctx.input
      ctx.output parsed i idx inside args fit
    have first := ScanPath.parent (limit := 4298) ⟨initial.1.append setupRun.1, by
      rw [List.length_append]; exact Nat.add_le_add initial.2 setupRun.2⟩
    rw [gateTrace, setupTrace, mem, c.count] at first
    rcases test with ⟨here, setup⟩ | ⟨endPC, invalid⟩
    · obtain ⟨u, last, final, result⟩ := ready.iterate ctx (img.after ctx first) wf here setup idx fit
      have valid : n < 128 ∧ i + 1 < rows.size := ⟨by rw [← c.count, ← mem]; exact setup.room, setup.present⟩
      simp only [stepEvents, if_pos ok, if_pos valid]
      rw [mem, c.count] at last
      refine ⟨u, first.trans last, final, ?_⟩
      rcases result with ⟨reject, bad⟩ | ⟨good, cursor, iteration⟩
      · exact .inl ⟨fun yes => yes.accepted reject, bad⟩
      · have room := setup.room
        rw [mem, c.count] at room iteration
        rw [mem, c.count, c.mask] at cursor
        exact .inr ⟨⟨ok, room, setup.present, good⟩, cursor, iteration⟩
    · rw [mem, c.count] at invalid
      have fail : ¬(n < 128 ∧ i + 1 < rows.size) := by omega
      simp only [stepEvents, if_pos ok, if_neg fail]
      refine ⟨y, first.relax (by decide), ready, .inl ⟨?_, endPC⟩⟩
      intro yes
      have := yes.room
      have := yes.present
      omega
  · simp only [stepEvents, if_neg no]
    rw [← gateTrace]
    exact ⟨x, .relax (.parent initial) (by decide), state, .inl ⟨fun yes => no yes.valid, bad⟩⟩

end Discv5.ENRDecode.X86_64
