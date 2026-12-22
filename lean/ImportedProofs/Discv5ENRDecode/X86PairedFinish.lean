import ImportedProofs.Discv5ENRDecode.X86PairedAuth
import ImportedProofs.Discv5ENRDecode.X86ScanPublic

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
open Crypto.X86_64 (Event)
open Discv5.Hash.X86_64 (allEvents)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


variable {m m' : Mem} {capacity : Nat}

theorem CommonReturn.reject (l : EntryRights base layout a s) (r : EntryRights base layout a v)
    (regs : s.regs = v.regs) (lf : Frame s t) (rf : Frame v w)
    (li : loaded (chunks layout) base t) (ri : loaded (chunks layout) base w)
    (lp : t.rip = base + 1158#64) (rp : w.rip = base + 1158#64) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w := by
  obtain ⟨_, u, first, trace, done, _⟩ := l.reject lp lf li
  obtain ⟨_, x, last, trace', done', _⟩ := r.reject rp rf ri
  refine ⟨u, x, .parent first.1 last.1 ?_, done.pc, done'.pc⟩
  simp only [trace, trace', rejectEvents, leaveEvents, regs]

theorem CommonReturn.accept (l : EntryRights base layout a s) (r : EntryRights base layout a v)
    (regs : s.regs = v.regs) (lf : Frame s t) (rf : Frame v w)
    (li : loaded (chunks layout) base t) (ri : loaded (chunks layout) base w)
    (lp : t.rip = base + 1154#64) (rp : w.rip = base + 1154#64) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w := by
  obtain ⟨_, u, first, trace, done, _⟩ := l.accept lp lf li
  obtain ⟨_, x, last, trace', done', _⟩ := r.accept rp rf ri
  refine ⟨u, x, .parent first.1 last.1 ?_, done.pc, done'.pc⟩
  simp only [trace, trace', leaveEvents, regs]

private theorem scan_witness
    (walk : PairWalk s off wire rows 3 0 0 none m t.mem true)
    (ctx : ScanContext base layout a s extent off wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) :
    ∃ record key, ScanResult s t off wire rows m record key := by
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  obtain ⟨record, point, req, out, count⟩ := walk.success parsed shape ctx.small
  have key := out.published ctx.mapping.toCountRights ctx.output wf
  exact ⟨record, point, req, out, count,
    key.trans (recordPublishedKey_matches record req.ordered req.publicKey req.length _)⟩

theorem DecoderContext.pair_finish (l : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire)
    (regs : s.regs = v.regs) (enough : 10240 ≤ capacity)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (shape : Portable.acceptedPrefix wire rows)
    (ls : ScanState s t a off wire rows) (rs : ScanState v w a off wire rows)
    (li : AuthImages base layout sha keccak sw kw s verifyAuth t) (ri : AuthImages base layout sha keccak sw kw v verifyAuth w)
    (lp : t.rip = base + 929#64) (rp : w.rip = base + 929#64)
    (lw : PairWalk s off wire rows 3 0 0 none m t.mem true)
    (rw' : PairWalk v off wire rows 3 0 0 none m' w.mem true) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w := by
  obtain ⟨_, _, first⟩ := scan_witness lw l.scan parsed shape
  obtain ⟨_, _, last⟩ := scan_witness rw' r.scan parsed shape
  obtain ⟨u, auth, stable, frame, answer⟩ := first.authenticate ls l.scan li lp l.auth parsed shape enough
  obtain ⟨x, auth', stable', frame', answer'⟩ := last.authenticate rs r.scan ri rp r.auth parsed shape enough
  refine Paired.finish (auth.pair auth' regs l.scan.table r.scan.table) ?_
  have left := (stable.scan l.scan li.caller).parent
  have right := (stable'.scan r.scan ri.caller).parent
  have gate := l.scan.mapping.toEntryRights
  have gate' := r.scan.mapping.toEntryRights
  rcases answer with ⟨pc, bad⟩ | ⟨pc, _, ok, _⟩ <;>
    rcases answer' with ⟨pc', bad'⟩ | ⟨pc', _, ok', _⟩
  · exact .reject gate gate' regs frame frame' left right pc pc'
  · rw [bad] at ok'; contradiction
  · rw [bad'] at ok; contradiction
  · exact .accept gate gate' regs frame frame' left right pc pc'

theorem DecoderContext.pair_sequence (l : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire) (regs : s.regs = v.regs)
    (enough : 10240 ≤ capacity)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (shape : Portable.acceptedPrefix wire rows)
    (ls : SequenceReady s t a off wire rows) (rs : SequenceReady v w a off wire rows)
    (lp : t.rip = base + 256#64) (rp : w.rip = base + 256#64)
    (stable : Stable a s t) (stable' : Stable a v w) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w := by
  have li := stable.images l.scan l.auth l.images
  have ri := stable'.images r.scan r.auth r.images
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  obtain ⟨u, result, scan, state, walk, dest⟩ := ls.scan l.scan li.caller lp wf parsed
  obtain ⟨x, result', scan', state', walk', dest'⟩ := rs.scan r.scan ri.caller rp wf parsed
  have holds : Stable a t u := scan.keeps_unwritable
  have holds' : Stable a w x := scan'.keeps_unwritable
  have next := holds.images l.scan l.auth li
  have next' := holds'.images r.scan r.auth ri
  refine Paired.finish (.scan scan scan' (scan_public regs)) ?_
  cases walk.same_result walk'
  cases result with
  | false => exact .reject l.scan.mapping.toEntryRights r.scan.mapping.toEntryRights regs state.frame state'.frame next.caller.parent next'.caller.parent dest dest'
  | true => exact l.pair_finish r regs enough parsed shape state state' next next' dest dest' walk walk'

end Discv5.ENRDecode.X86_64
