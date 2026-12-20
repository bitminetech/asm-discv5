import ImportedProofs.Secp256k1Sign.RestoredARM64

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_inside)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (BoundedTrace exit_data leave statusCode exit_effect)

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

variable {layout : LinkLayout} {s t out : State}
    {c : Nested false .linux (signAddress s.pc layout)}

theorem Scheduled.resident {env : BorrowEnvironment (callScope layout s) (fun _ => True)}
    {tick actual events} (run : Scheduled c env tick actual events out)
    (call : Launch layout s.pc t (inputs s) c)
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
  refine (run.2.2.1 _ (.inl (.inl (.inl code))) ?_).trans (site.outside _ off)
  rintro (hit | hit)
  · rw [site.private_window] at hit
    exact off (regionSlice_inside _ 0 2032 entry.stackGrant.valid
      (by change 0 + 2032 ≤ 2320; decide) _ hit)
  · rw [site.output_eq] at hit
    exact apart _ ⟨hit,code⟩

theorem CallerEntry.status_path (entry : CallerEntry layout s)
    (pc : out.pc = s.pc + 0x8c#64) (live : out.status = .Running)
    (loaded : (image layout s.pc).CodeLoaded out.mem) :
    BoundedTrace (program s.pc layout) out (translate out) 3 (callScope layout s) := by
  obtain ⟨_,_,_,_,_,_,cmp,cond,move,_⟩ := decoded layout
  have first := single_bound cmp (by decide) pc loaded live
    (fun j hj => pc ▸ protect_prefix (entry.wrapperFetch 0x8c (by decide) j hj))
    (.localStep (by decide +kernel)) rfl
  let next := runDecoded [compareKey] out
  have addr : next.pc = s.pc + 0x90#64 := by
    change out.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have second := single_bound cond (by decide) addr loaded live
    (fun j hj => addr ▸ protect_prefix (entry.wrapperFetch 0x90 (by decide) j hj))
    (.localStep (by decide +kernel)) rfl
  have both : BoundedTrace (program s.pc layout) out (test out) 2 (callScope layout s) :=
    first.append second
  unfold translate
  split
  next key =>
    have atMove : (test out).pc = s.pc + 0x94#64 := by
      rw [branch, if_pos key]
      change out.pc + 4#64 + 4#64 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have code : (image layout s.pc).CodeLoaded (test out).mem := by
      rw [branch, if_pos key]; exact loaded
    have running : (runDecoded statusCode (test out)).status = .Running := by
      rw [branch, if_pos key]; exact live
    have tail := fragment_bound move atMove code running (scope := callScope layout s)
      (fun _ hit => .inl (.inl (.inl hit)))
      (fun e he item hi j hj => .inl (free_decoded statusCode _ (by decide +kernel) e he item hi j hj))
    exact both.append tail
  next => exact both.weaken (by decide)

theorem Scheduled.suffix {env : BorrowEnvironment (callScope layout s) (fun _ => True)}
    {tick actual events} (run : Scheduled c env tick actual events out)
    (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t)
    (apart : (output s).Disjoint (wrapperCode s)) :
    BoundedTrace (program s.pc layout) out (doneState (translate out)) (3 + leave.length)
      (callScope layout s) := by
  have post := run.2.1
  have site := hash.site entry call.dispatches
  have frame := run.frame (call.saved_frame entry hash) site.visible
  have code := run.resident call entry hash apart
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

end Discv5.IDSign.ARM64
