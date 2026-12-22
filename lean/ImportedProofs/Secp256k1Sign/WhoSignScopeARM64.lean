import ImportedProofs.Secp256k1Sign.WhoSignARM64

namespace Discv5.IDSign.ARM64.Embedded

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_inside)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope)
open Discv5.IDVerify.ARM64 (FetchedTrace BoundedTrace exit_data leave exit_effect)

set_option maxHeartbeats 4000000
set_option maxRecDepth 42000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

/-- The caller keeps its own code, stack and mutable buffers in scope.
Only the signer footprint is needed for the prefix and suffix. -/
structure Includes (layout : LinkLayout) (s : State) (scope : BorrowScope) : Prop where
  seen : ∀ p, (callScope layout s).protected p → scope.protected p
  write : ∀ p, (callScope layout s).exclusive p → scope.exclusive p

variable {layout : LinkLayout} {s t out : State} {scope : BorrowScope}
    {c : Nested false .linux (signAddress s.pc layout)}

theorem Includes.access (g : Includes layout s scope) {e}
    (h : CallAccess (callScope layout s) e) : CallAccess scope e :=
  ⟨fun p r => g.seen p (h.1 p r),fun p w => g.write p (h.2.1 p w),h.2.2⟩

theorem visible {child : State} (g : Includes layout s scope) (site : Site layout s child)
    (i : Nat) (hi : i < 96) :
    let p := s.sp - 96 + BitVec.ofNat 64 i
    scope.protected p ∧ ¬(borrowScope false .linux (signAddress s.pc layout) child).exclusive p :=
  ⟨g.seen _ (site.visible i hi).1,(site.visible i hi).2⟩

theorem returned {env : BorrowEnvironment scope (fun _ => True)}
    {tick actual events out} (run : Scheduled c env tick actual events out)
    (g : Includes layout s scope) (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t) :
    Returned s (doneState (translate out)) (out.readReg64 .x0) := by
  have site := hash.site entry call.dispatches
  have frame := run.frame (call.saved_frame entry hash) (visible g site)
  obtain ⟨pc, stack, regs, result, writes, live⟩ := (call.resumed run.2.1).returned frame
  rw [hash.output] at writes
  refine ⟨pc, stack, regs, result, ⟨writes.code, ?_, writes.success⟩, live.trans run.2.1.live⟩
  intro failed i
  apply (writes.failure failed i).trans
  apply site.outside
  intro hit
  exact entry.outputSeparate _ ⟨hit,caller_region_contains_offset _ entry.outputGrant.valid i.val i.isLt⟩

theorem resident {env : BorrowEnvironment scope (fun _ => True)}
    {tick actual events} (run : Scheduled c env tick actual events out)
    (g : Includes layout s scope) (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t)
    (apart : (output s).Disjoint (wrapperCode s)) :
    (image layout s.pc).CodeLoaded out.mem := by
  have site := hash.site entry call.dispatches
  apply Discv5.Hash.ARM64.native_image_preserved entry.wrapper
  intro i hi
  have size : (image layout s.pc).code.length = 184 := by cases layout <;> rfl
  rw [size] at hi
  have code := entry.wrapperAddress i hi
  have off : ¬ (stack s).Contains (s.pc + BitVec.ofNat 64 i) :=
    fun p => entry.codeSeparate _ ⟨p,code⟩
  refine (run.2.2.1 _ (g.seen _ (.inl (.inl (.inl code)))) ?_).trans (site.outside _ off)
  rintro (hit | hit)
  · rw [site.private_window] at hit
    exact off (regionSlice_inside _ 0 2032 entry.stackGrant.valid
      (by change 0 + 2032 ≤ 2320; decide) _ hit)
  · rw [site.output_eq] at hit
    exact apart _ ⟨hit,code⟩

theorem suffix {env : BorrowEnvironment scope (fun _ => True)}
    {tick actual events} (run : Scheduled c env tick actual events out)
    (g : Includes layout s scope) (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t)
    (apart : (output s).Disjoint (wrapperCode s)) :
    BoundedTrace (program s.pc layout) out (doneState (translate out)) (3 + leave.length)
      (callScope layout s) := by
  have post := run.2.1
  have site := hash.site entry call.dispatches
  have frame := run.frame (call.saved_frame entry hash) (visible g site)
  have code := resident run g call entry hash apart
  have status := entry.status_path (post.pc.trans call.dispatches.link) post.live code
  have done := exit_effect _ frame.access
  have tailCode : (image layout s.pc).CodeLoaded (translate out).mem := by
    rw [(status_effect out).2.2.1]; exact code
  have base : (saved s).base = (translate out).sp + 192#64 := by
    rw [frame.stack]
    change s.sp - 96#64 = _
    bv_omega
  have valid : (saved s).Valid :=
    stackRegion_valid _ 96 (Nat.le_trans (by decide) entry.stackSize)
  have seen := exit_data frame.access (saved s) valid rfl base
  have tail := fragment_bound (decoded layout).2.2.2.2.2.2.2.2.2 (call.resumed post).pc tailCode
    (done.live.trans ((status_effect out).2.2.2.2.trans post.live))
    (scope := callScope layout s) (fun _ hit => .inl (.inl (.inl hit)))
    (fun e he item hi j hj => .inl (saved_inside entry _ (seen e he item hi j hj)))
  exact status.append tail

theorem exit_trace {env : BorrowEnvironment scope (fun _ => True)}
    {tick actual events} (run : Scheduled c env tick actual events out)
    (g : Includes layout s scope) (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t)
    (apart : (output s).Disjoint (wrapperCode s)) :
    FetchedTrace (program s.pc layout) out (exitEvents out) (doneState (translate out)) := by
  have post := run.2.1
  have code := resident run g call entry hash apart
  have status := status_trace (post.pc.trans call.dispatches.link) post.live code
  have done := returned run g call entry hash
  have tailCode : (image layout s.pc).CodeLoaded (translate out).mem := by
    rw [(status_effect out).2.2.1]; exact code
  exact status.append (fragment_trace (decoded layout).2.2.2.2.2.2.2.2.2
    (call.resumed post).pc tailCode done.live)

end Discv5.IDSign.ARM64.Embedded
