import ImportedProofs.Discv5OnAddNode.X86_64Joint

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



variable {i j : Nat} {m m' : Mem}

/-- The two concrete outputs used by the parent have the common trace,
    the same instruction ceiling and each decoder's full postcondition. -/
def Together (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s v : Cpu) (extent off : Nat) (wire : ByteArray)
    (t w : Cpu) (budget : Nat) : Prop :=
  ∃ u x, Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x budget ∧
    DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u budget ∧
    DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire w x budget ∧
    Finished s u wire ∧ Finished v x wire

theorem Together.prepend (head : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x i)
    (l : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u i)
    (r : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire w x i)
    (last : Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire u x j) :
    Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w (i+j) := by
  obtain ⟨_,_,path,lp,rp,ld,rd⟩ := last
  exact ⟨_,_,head.trans path,.trans l lp,.trans r rp,ld,rd⟩

theorem Together.relax (path : Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w i)
    (le : i ≤ j) : Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w j := by
  obtain ⟨_,_,same,lp,rp,ld,rd⟩ := path
  exact ⟨_,_,same.relax le,.relax lp le,.relax rp le,ld,rd⟩

theorem Together.parent (l : Limited i (family base layout) a t one u)
    (r : Limited i (family base layout) a w two x) (eq : one = two)
    (ld : Finished s u wire) (rd : Finished v x wire) :
    Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w i :=
  ⟨_,_,(Joint.parent l.1 r.1 eq).relax l.2,.parent l,.parent r,ld,rd⟩

theorem Together.reject (l : EntryRights base layout a s) (r : EntryRights base layout a v)
    (regs : s.regs = v.regs) (lf : Frame s t) (rf : Frame v w)
    (li : loaded (chunks layout) base t) (ri : loaded (chunks layout) base w)
    (lp : t.rip = base + 1158#64) (rp : w.rip = base + 1158#64)
    (enough : 10240 ≤ scratchCapacity s) (cap : scratchCapacity s = scratchCapacity v)
    (bad : reference (scratchCapacity s) wire = .invalidRecord) :
    Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w 16 := by
  obtain ⟨_, _, first, trace, done, status, _⟩ := l.reject lp lf li
  obtain ⟨_, _, last, trace', done', status', _⟩ := r.reject rp rf ri
  refine .parent first last ?_ (.invalid done status enough bad)
    (.invalid done' status' (cap ▸ enough) (by rw [← cap]; exact bad))
  simp only [trace, trace', rejectEvents, leaveEvents, regs]

private theorem paired_witness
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

theorem DecoderContext.joint_finish (l : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire)
    (regs : s.regs = v.regs) (enough : 10240 ≤ scratchCapacity s)
    (cap : scratchCapacity s = scratchCapacity v)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (shape : Portable.acceptedPrefix wire rows)
    (ls : ScanState s t a off wire rows) (rs : ScanState v w a off wire rows)
    (li : AuthImages base layout sha keccak sw kw s verifyAuth t) (ri : AuthImages base layout sha keccak sw kw v verifyAuth w)
    (lp : t.rip = base + 929#64) (rp : w.rip = base + 929#64)
    (empty : Blank s m) (empty' : Blank v m')
    (lw : PairWalk s off wire rows 3 0 0 none m t.mem true)
    (rw' : PairWalk v off wire rows 3 0 0 none m' w.mem true) :
    Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w (authenticationBudget + 16) := by
  obtain ⟨_, _, first⟩ := paired_witness lw l.scan parsed shape
  obtain ⟨_, _, last⟩ := paired_witness rw' r.scan parsed shape
  obtain ⟨u, auth, stable, frame, answer⟩ := first.authenticate ls l.scan li lp l.auth parsed shape enough
  obtain ⟨x, auth', stable', frame', answer'⟩ := last.authenticate rs r.scan ri rp r.auth parsed shape enough
  refine Together.prepend (auth.joint auth' regs l.scan.table r.scan.table) (.auth auth) (.auth auth') ?_
  have left := (stable.scan l.scan li.caller).parent
  have right := (stable'.scan r.scan ri.caller).parent
  have gate := l.scan.mapping.toEntryRights
  have gate' := r.scan.mapping.toEntryRights
  rcases answer with ⟨pc, bad⟩ | ⟨pc, _, ok, pub⟩ <;>
    rcases answer' with ⟨pc', bad'⟩ | ⟨pc', _, ok', pub'⟩
  · exact .reject gate gate' regs frame frame' left right pc pc' enough cap bad
  · rw [bad] at ok'; contradiction
  · rw [bad'] at ok; contradiction
  · obtain ⟨_,_,tail,eq,done,status,mem⟩ := gate.accept pc frame left
    obtain ⟨_,_,tail',eq',done',status',mem'⟩ := gate'.accept pc' frame' right
    refine Together.parent tail tail' ?_ ⟨⟨_,done⟩,?_,?_,fun lt => False.elim (Nat.not_lt.mpr enough lt)⟩
      ⟨⟨_,done'⟩,?_,?_,fun lt => False.elim (Nat.not_lt.mpr (cap ▸ enough) lt)⟩
    · simp only [eq, eq',leaveEvents,regs]
    · rw [ok]; exact status
    · intro c checked
      rw [ok] at checked
      cases checked
      rw [mem]
      exact pub.publish first l.scan.mapping.toCountRights l.scan.output empty ls l.scan.small parsed shape ok
    · rw [← cap,ok']; exact status'
    · intro c checked
      rw [← cap,ok'] at checked
      cases checked
      rw [mem']
      exact pub'.publish last r.scan.mapping.toCountRights r.scan.output empty' rs r.scan.small parsed shape ok'

theorem DecoderContext.joint_sequence (l : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire) (regs : s.regs = v.regs)
    (enough : 10240 ≤ scratchCapacity s)
    (cap : scratchCapacity s = scratchCapacity v)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (shape : Portable.acceptedPrefix wire rows)
    (ls : SequenceReady s t a off wire rows) (rs : SequenceReady v w a off wire rows)
    (lp : t.rip = base + 256#64) (rp : w.rip = base + 256#64)
    (stable : Stable a s t) (stable' : Stable a v w)
    (empty : Blank s (scanMemory s t.mem t.regs.rax))
    (empty' : Blank v (scanMemory v w.mem w.regs.rax)) :
    Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w scanBudget := by
  have li := stable.images l.scan l.auth l.images
  have ri := stable'.images r.scan r.auth r.images
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  obtain ⟨u, result, scan, state, walk, dest⟩ := ls.scan l.scan li.caller lp wf parsed
  obtain ⟨x, result', scan', state', walk', dest'⟩ := rs.scan r.scan ri.caller rp wf parsed
  have holds : Stable a t u := scan.keeps_unwritable
  have holds' : Stable a w x := scan'.keeps_unwritable
  have next := holds.images l.scan l.auth li
  have next' := holds'.images r.scan r.auth ri
  refine Together.prepend (.scan scan scan' (scan_public regs)) (.scan scan) (.scan scan') ?_
  cases walk.same_result walk'
  cases result with
  | false => exact Together.relax (.reject l.scan.mapping.toEntryRights r.scan.mapping.toEntryRights regs state.frame state'.frame next.caller.parent next'.caller.parent dest dest'
      enough cap (walk.reject parsed enough)) (by omega)
  | true => exact l.joint_finish r regs enough cap parsed shape state state' next next' dest dest' empty empty' walk walk'

end Discv5.ENRDecode.X86_64
