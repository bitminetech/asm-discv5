import ImportedProofs.Discv5OnAddNode.X86_64Together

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



variable {events other : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace second : List Rlp.Baseline.Event}

theorem DecoderContext.joint_parse (l : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire) (regs : s.regs = v.regs)
    (enough : 10240 ≤ scratchCapacity s) (cap : scratchCapacity s = scratchCapacity v)
    (lc : Cleared base layout a s t events) (rc : Cleared base layout a v w other)
    (p : Parsed base layout a s t u extent off wire len trace)
    (q : Parsed base layout a v w x extent off wire len second) :
    Together base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire u x recordBudget := by
  have h := l.scan.mapping
  have k := r.scan.mapping
  cases parsed : Discv5.RLPDecode.reference .enr wire with
  | error failure =>
    obtain ⟨bad, _, y, steps, eq, done, status, _⟩ := p.reject lc h l.separate enough parsed
    obtain ⟨_, _, z, steps', eq', done', status', _⟩ := q.reject rc k r.separate enough parsed
    refine Together.relax (.parent steps steps' ?_ (.invalid done status enough bad)
      (.invalid done' status' (cap ▸ enough) (by rw [← cap]; exact bad))) (by unfold recordBudget; omega)
    simp only [eq, eq', rejectEvents, leaveEvents, regs]
  | ok rows =>
    have preEq : prefixEvents base s off rows = prefixEvents base v off rows := by
      cases s; cases v; dsimp only at regs; subst_vars; rfl
    have first := p.prefix_result lc h l.separate l.scan.table l.scan.input l.scan.load l.scan.valid parsed enough
    have last := q.prefix_result rc k r.separate r.scan.table r.scan.input r.scan.load r.scan.valid parsed enough
    rcases first with ⟨invalid, bad, _, _, y, steps, eq, done, status, _⟩ |
      ⟨shape, _, c, y, _, steps, eq, cp, call, pc, ready, _, _, pr, prepared⟩
    · obtain ⟨_, _, _, _, z, steps', eq', done', status', _⟩ := last.resolve_right fun ok => bad ok.1
      refine Together.relax (.parent steps steps' ?_ (.invalid done status enough invalid)
        (.invalid done' status' (cap ▸ enough) (by rw [← cap]; exact invalid))) (by unfold recordBudget; omega)
      simp only [eq, eq', preEq, rejectEvents, leaveEvents, regs]
    obtain ⟨_, _, c', z, _, steps', eq', cp', call', pc', ready', _, _, pr', prepared'⟩ :=
      last.resolve_left fun no => no.2.1 shape
    have path := (ScanPath.parent steps).trans (.load .sequence call)
    have path' := (ScanPath.parent steps').trans (.load .sequence call')
    have fixed := ((lc.stable h.toClearRights).trans (p.stable l.write)).trans
      (show Stable a u y from path.keeps_unwritable)
    have fixed' := ((rc.stable k.toClearRights).trans (q.stable r.write)).trans
      (show Stable a x z from path'.keeps_unwritable)
    have empty := p.blank lc l.scan l.disjoint pr prepared call
    have empty' := q.blank rc r.scan r.disjoint pr' prepared' call'
    refine Together.prepend (.scan path path' ?_) (.scan path) (.scan path')
      (l.joint_sequence r regs enough cap parsed shape ready ready' pc pc' fixed fixed' empty empty')
    rw [eq, eq', preEq, call.events pr cp prepared.start, call'.events pr' cp' prepared'.start]
    simp only [localBase, dataBase, regs]

theorem Joint.clear (l : EntryRights base layout a s) (r : EntryRights base layout a v)
    (regs : s.regs = v.regs) (fits : 10240 ≤ scratchCapacity s) (fits' : 10240 ≤ scratchCapacity v)
    (lc : Cleared base layout a s t events) (rc : Cleared base layout a v w other) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire s t v w 3300 := by
  have eq : clearPrefixTrace layout s = clearPrefixTrace layout v := by
    simp only [l.clear_events fits, r.clear_events fits', clearSetupEvents, checkEvents, callSlot, regs]
  refine ⟨_, .clear lc, ?_, ?_⟩
  · rw [eq, lc.same_events rc l r regs]
    exact .clear rc
  · rw [List.length_append, List.length_map, List.length_map, lc.length]
    simp only [clearPrefixTrace,checkedTrace,List.length_append,Crypto.P256.PointLoad.X86_64.parent_trace_length,
      List.length_cons,List.length_nil]
    decide

theorem Joint.parse (l : CountRights base layout a s wire) (r : CountRights base layout a v wire)
    (regs : s.regs = v.regs)
    (lc : Cleared base layout a s t events) (rc : Cleared base layout a v w other)
    (p : Parsed base layout a s t u extent off wire len trace)
    (q : Parsed base layout a v w x extent off wire len second) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x 617000 := by
  have eq : parseTrace layout t = parseTrace layout w := by
    simp only [l.parse_events lc len, r.parse_events rc len, parseSetupEvents, lengthEvents, callSlot, regs]
  refine ⟨_, .parse p, ?_, ?_⟩
  · rw [eq, p.same_events q regs]
    exact .parse q
  · have small := len.2
    have bound := p.length
    simp only [List.length_append,List.length_map,parseTrace,lengthTrace]
    split <;> count_steps


theorem DecoderEntry.joint (l : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire)
    (regs : s.regs = v.regs) (cap : scratchCapacity s = scratchCapacity v)
    (fits : 10240 ≤ scratchCapacity s) :
    ∃ u x, Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire s u v x instructionBudget ∧
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s u instructionBudget ∧
      DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire v x instructionBudget ∧
      Finished s u wire ∧ Finished v x wire ∧ Stable a s u ∧ Stable a v x := by
  have fits' : 10240 ≤ scratchCapacity v := cap ▸ fits
  have h := l.count fits
  have k := r.count fits'
  by_cases inside : 0 < wire.size ∧ wire.size ≤ 300
  · have left := l.context fits inside
    have right := r.context fits' inside
    obtain ⟨t, _, lc⟩ := h.toClearRights.clear fits
    obtain ⟨w, _, rc⟩ := k.toClearRights.clear fits'
    obtain ⟨u, _, p⟩ := left.scan.mapping.parse lc inside
    obtain ⟨x, _, q⟩ := right.scan.mapping.parse rc inside
    have both := Together.prepend (.clear l.gate r.gate regs fits fits' lc rc) (.clear lc) (.clear rc)
      (Together.prepend (.parse h k regs lc rc p q) (.parse p) (.parse q)
        (left.joint_parse right regs fits cap lc rc p q))
    obtain ⟨_,_,same,path,path',done,done'⟩ := both
    refine ⟨_,_,same,path,path',done,done',?_⟩
    obtain ⟨_,run,run',_⟩ := same
    exact ⟨run.stable left,run'.stable right⟩
  · obtain ⟨bad,t,_,_,u,lc,steps,eq,done,status,_⟩ := h.reject_length fits (by omega)
    obtain ⟨bad',w,_,_,x,rc,steps',eq',done',status',_⟩ := k.reject_length fits' (by omega)
    have bound : 3300+40 ≤ instructionBudget := by unfold instructionBudget; omega
    refine ⟨u,x,Joint.relax (Joint.trans (.clear l.gate r.gate regs fits fits' lc rc)
      (Joint.relax (.parent steps.1 steps'.1 ?_) steps.2)) bound,
      .relax (.trans (.clear lc) (.parent steps)) bound,.relax (.trans (.clear rc) (.parent steps')) bound,
      .invalid done status fits bad,.invalid done' status' fits' bad',
      (lc.stable h.toClearRights).trans steps.1.keeps_unwritable,
      (rc.stable k.toClearRights).trans steps'.1.keeps_unwritable⟩
    simp only [eq,eq',lengthEvents,rejectEvents,leaveEvents,regs]

end Discv5.ENRDecode.X86_64
