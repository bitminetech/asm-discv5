import ImportedProofs.Discv5OnAddNode.X86_64DecoderRegs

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


/-- Two native executions with a common observed instruction sequence
    and one bound for that same sequence. -/
def Joint (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s v : Cpu) (extent off : Nat) (wire : ByteArray)
    (t u w x : Cpu) (budget : Nat) : Prop :=
  ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u ∧
    Execution base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire w obs x ∧
    obs.length ≤ budget


variable {i j : Nat}

theorem Joint.trans (left : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x i)
    (right : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire u y x z j) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t y w z (i+j) := by
  obtain ⟨_,l,r,h⟩ := left
  obtain ⟨_,l',r',k⟩ := right
  exact ⟨_,.trans l l',.trans r r',by rw [List.length_append]; exact Nat.add_le_add h k⟩

theorem Joint.relax (path : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x i) (limit : i ≤ j) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x j := by
  obtain ⟨obs,l,r,h⟩ := path
  exact ⟨obs,l,r,Nat.le_trans h limit⟩

theorem Joint.parent (l : LinkedReplay (family base layout) a t one u)
    (r : LinkedReplay (family base layout) a w two x) (eq : one = two) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x one.length := by
  subst two
  exact ⟨_, .parent l, .parent r, by simp only [List.length_map,Nat.le_refl]⟩

theorem Joint.scan {left right : List ScanEvent}
    (l : ScanPath base layout a t u fuel left) (r : ScanPath base layout a w x fuel right)
    (eq : left = right) : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x fuel := by
  subst right
  exact ⟨_, l.observe.1, r.observe.1,
    (l.observe (s := s) (off := off) (wire := wire) (extent := extent) (sha := sha) (keccak := keccak)
      (sw := sw) (kw := kw) (pointAuth := pointAuth) (verifyAuth := verifyAuth)).2⟩

theorem Joint.copy {src dst src' dst' : Val} {left right : List Discv5.Copy.X86_64.Observation}
    (l : Copied base layout a e t u src dst n left) (r : Copied base layout a e w x src' dst' n right)
    (eq : seenCopy layout e t left = seenCopy layout e w right) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x (n+5) := by
  refine ⟨_, .copy l, ?_, by simp only [List.length_append,List.length_map,edgeTrace,List.length_cons,List.length_nil,l.length]; omega⟩
  have path : Execution base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire w
      ((seenCopy layout e w right).map ScanEvent.observe) x := by
    simp only [seenCopy, List.map_append, List.map_map]
    exact .copy r
  rw [← eq] at path
  simp only [seenCopy, List.map_append, List.map_map] at path
  exact path


theorem Joint.hash {src dst src' dst' : Val}
    (l : HashCall base layout a e sha keccak sw kw s t u src dst n one)
    (r : HashCall base layout a e sha keccak sw kw v w x src' dst' n two)
    (regs : s.regs = v.regs) (p : src = src') (q : dst = dst')
    (le : edgeTrace e layout t = callEvents base (localBase s) layout e)
    (re : edgeTrace e layout w = callEvents base (localBase v) layout e) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x 60334 := by
  have sp : localBase s = localBase v := by rw [localBase, localBase, regs]
  refine ⟨_, .hash l, ?_, ?_⟩
  · rw [le, sp, ← re, l.same_events r regs p q]
    exact .hash r
  · have bound := l.run.ceiling
    simp only [List.length_append,List.length_map,edgeTrace,List.length_cons,List.length_nil]
    omega

variable {key : ByteArray}

theorem PointStep.joint (l : PointStep base layout a pointAuth s t u key one)
    (r : PointStep base layout a pointAuth v w x key two) (regs : s.regs = v.regs) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t (pointTest u) w (pointTest x)
      (Discv5.Imported.Secp256k1Decompress.X86_64.maxSteps+100) := by
  obtain ⟨ops, first, last⟩ := l.call.execution.pair r.call.execution l.call.boundary.start
    (l.call.public_inputs r.call regs)
  have lc : PointCall base layout a pointAuth s t u key ops :=
    ⟨l.call.setup, l.call.call, l.call.boundary, first, l.call.count, l.call.keyBytes, l.call.front, l.call.edge⟩
  have rc : PointCall base layout a pointAuth v w x key ops :=
    ⟨r.call.setup, r.call.call, r.call.boundary, last, r.call.count, r.call.keyBytes, r.call.front, r.call.edge⟩
  have body : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x (Discv5.Imported.Secp256k1Decompress.X86_64.maxSteps+50) := by
    refine ⟨_, .point lc, ?_, ?_⟩
    have stack : localBase s = localBase v := by rw [localBase, localBase, regs]
    have out : outputBase s = outputBase v := by rw [outputBase, outputBase, regs]
    · rw [lc.front, lc.edge, stack, out, ← rc.front, ← rc.edge]
      exact .point rc
    · have h := first.bound
      simp only [List.length_append,List.length_map,Crypto.P256.PointLoad.X86_64.parent_trace_length,
        Block.ops,edgeTrace,List.length_cons,List.length_nil]
      omega
  refine Joint.relax (body.trans (.parent l.branch r.branch
    (trace959 first.result.live last.result.live (lc.result.1.trans rc.result.1.symm)))) ?_
  simp only [Crypto.P256.PointLoad.X86_64.parent_trace_length,Block.ops,List.length_cons,List.length_nil]
  omega

open Discv5.Imported.Secp256k1Verify.X86_64 (nativeInput)

theorem VerifyStep.joint (l : VerifyStep base layout a verifyAuth s t u one)
    (r : VerifyStep base layout a verifyAuth v w x two) (regs : s.regs = v.regs)
    (args : nativeInput (verifyChild base layout t) = nativeInput (verifyChild base layout w)) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x (Discv5.Imported.Secp256k1Verify.X86_64.acceptedBound+100) := by
  obtain ⟨ops, first, last⟩ := l.run.pair r.run l.boundary.ip (l.public_inputs r regs args)
  have lc : VerifyStep base layout a verifyAuth s t u ops :=
    ⟨l.setup, l.call, l.boundary, first, l.front, l.edge⟩
  have rc : VerifyStep base layout a verifyAuth v w x ops :=
    ⟨r.setup, r.call, r.boundary, last, r.front, r.edge⟩
  have stack : localBase s = localBase v := by rw [localBase, localBase, regs]
  refine ⟨_, .verify lc, ?_, ?_⟩
  · rw [lc.front, lc.edge, stack, ← rc.front, ← rc.edge]
    exact .verify rc
  · have h := first.bound
    simp only [List.length_append,List.length_map,Crypto.P256.PointLoad.X86_64.parent_trace_length,
      Block.ops,edgeTrace,List.length_cons,List.length_nil]
    omega

theorem Joint.signature {left right : List Discv5.Copy.X86_64.Observation}
    (l : SignatureStep base layout a s t u off rows left)
    (r : SignatureStep base layout a v w x off rows right)
    (regs : s.regs = v.regs) (ls : ScanState s t a off wire rows) (rs : ScanState v w a off wire rows)
    (gl : TableRights s a) (gr : TableRights v a) (pc : t.rip = w.rip) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x ((parentTrace Block.at994.ops t).length + (64+5)) := by
  refine .trans (.parent l.setup r.setup (trace994 ls rs gl gr pc (by rw [regs]) (by rw [regs])))
    (.copy l.call r.call ?_)
  rw [l.visible, r.visible]
  simp only [localBase, keyAddress, dataBase, signaturePtr, regs]

theorem Joint.content {m k : Cpu} {h j : List Discv5.RLPHeader.X86_64.Access}
    {left right : List Discv5.Copy.X86_64.Observation}
    (l : ContentStep base layout a s t m u off wire rows h left)
    (r : ContentStep base layout a v w k x off wire rows j right)
    (regs : s.regs = v.regs) (gl : TableRights s a) (gr : TableRights v a) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x
      ((parentTrace Block.at1020.ops t).length + (68 + ((parentTrace Block.at1066.ops m).length +
        (contentSize wire rows + 5)))) := by
  have head := trace1020 l.state r.state gl gr (l.pc.trans r.pc.symm) (by rw [regs]) (by rw [regs])
  have sp : localBase s = localBase v := by rw [localBase, localBase, regs]
  have header : Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire (headerSetup t) m (headerSetup w) k 68 := by
    refine ⟨_, .header l.header, ?_, ?_⟩
    · rw [l.edge, sp, ← r.edge, l.header.same_events r.header regs l.regs r.regs l.args r.args]
      exact .header r.header
    · have bound := l.header.bound
      simp only [List.length_append,List.length_map,edgeTrace,List.length_cons,List.length_nil]
      omega
  refine .trans (.parent l.setup r.setup head) (.trans header (.trans
    (.parent l.suffix.setup r.suffix.setup ?_) (.copy l.suffix.call r.suffix.call ?_)))
  · rw [l.suffix.front, r.suffix.front, sp]
  · rw [l.suffix.visible, r.suffix.visible, sp]
    simp only [keyAddress, dataBase, workPtr, regs]

theorem SignedPath.joint
    (l : SignedPath base layout a sha keccak sw kw s off wire rows t u)
    (r : SignedPath base layout a sha keccak sw kw v off wire rows w x)
    (regs : s.regs = v.regs) (ls : ScanState s t a off wire rows) (rs : ScanState v w a off wire rows)
    (gl : TableRights s a) (gr : TableRights v a) (pc : t.rip = w.rip) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x 61000 := by
  cases l with
  | run sig content digest =>
    cases r with
    | run sig' content' digest' =>
      refine Joint.relax (.trans (.signature sig sig' regs ls rs gl gr pc)
        (.trans (.content content content' regs gl gr)
          (.trans (.parent digest.setup digest'.setup (digest.front.trans digest'.front.symm))
            (.hash digest.call digest'.call regs ?_ ?_ digest.edge digest'.edge)))) ?_
      · simp only [contentPtr, workPtr, regs]
      · simp only [digestPtr, workPtr, regs]
      · have size := digest.call.run.entry.countBound
        unfold signedSize at size
        simp only [Crypto.P256.PointLoad.X86_64.parent_trace_length,Block.ops,List.length_cons,List.length_nil]
        omega

theorem VerdictPath.joint
    (l : VerdictPath base layout a verifyAuth sha keccak sw kw s off wire rows t u)
    (r : VerdictPath base layout a verifyAuth sha keccak sw kw v off wire rows w x)
    (regs : s.regs = v.regs) (gl : TableRights s a) (gr : TableRights v a) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x (Discv5.Imported.Secp256k1Verify.X86_64.acceptedBound+62000) := by
  cases l with
  | run body check last state pc args eq =>
    cases r with
    | run body' check' last' state' pc' args' eq' =>
      have input := args.unique args'
      refine Joint.relax (.trans (body.joint body' regs state state' gl gr (pc.trans pc'.symm))
        (.trans (check.joint check' regs input) (.parent last.1 last'.1 ?_))) ?_
      · rw [eq, eq', check.run.result.status, check'.run.result.status, input, regs]
      · have bound := last.2
        omega

theorem AuthPath.joint
    (l : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u)
    (r : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw v off wire rows w x)
    (regs : s.regs = v.regs) (gl : TableRights s a) (gr : TableRights v a) :
    Joint base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x authenticationBudget := by
  cases l with
  | invalid point req fail =>
    cases r with
    | invalid point' req' _ =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      cases (h.unique h').2
      refine Joint.relax (point.joint point' regs) ?_
      unfold authenticationBudget
      omega
    | checked _ _ _ req' ok =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      rw [(h.unique h').2] at fail
      exact False.elim (ok fail)
  | checked point node tail req ok =>
    cases r with
    | invalid _ req' fail =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      rw [← (h.unique h').2] at fail
      exact False.elim (ok fail)
    | checked point' node' tail' req' _ =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      cases (h.unique h').2
      refine Joint.relax (.trans (point.joint point' regs)
        (.trans (.parent node.setup node'.setup (node.front.trans node'.front.symm))
          (.trans (.hash node.call node'.call regs ?_ ?_ node.edge node'.edge)
            (tail.joint tail' regs gl gr)))) ?_
      · rw [pointPtr, pointPtr, regs]
      · rw [outputBase, outputBase, regs]
      · simp only [authenticationBudget,Crypto.P256.PointLoad.X86_64.parent_trace_length,
          Block.ops,List.length_cons,List.length_nil]
        omega

end Discv5.ENRDecode.X86_64
