import ImportedProofs.Discv5SendMessage.X86_64Scan

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {base : Address} {prior : Cpu}

structure FindHost (l : Layout) (code : Address → Prop) (authority : SessionFind.X86_64.Authority) (s : Cpu) : Prop where
  callerImage : SessionFind.X86_64.ImageLoaded s.rip s.mem
  calleeImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (SessionFind.X86_64.target s.rip) s.mem
  callerCodeValid : (SessionFind.X86_64.callerCode s).Valid
  calleeCodeValid : (SessionFind.X86_64.calleeCode s).Valid
  calleeBelow : 6800 ≤ s.rip.toNat
  separateCode : (SessionFind.X86_64.calleeCode s).Disjoint (SessionFind.X86_64.callerCode s)
  callerExecutable : Executable authority.toAuthority (SessionFind.X86_64.callerCode s)
  calleeExecutable : Executable authority.toAuthority (SessionFind.X86_64.calleeCode s)
  returnCanonical : canonical (SessionFind.X86_64.continuation s) = true
  returnExecutable : authority.exec (SessionFind.X86_64.continuation s)
  returnSeparate : ¬(SessionFind.X86_64.callerCode s).Contains (SessionFind.X86_64.continuation s) ∧ ¬(SessionFind.X86_64.calleeCode s).Contains (SessionFind.X86_64.continuation s)
  image : ∀ q, (SessionFind.X86_64.callerCode s).Contains q ∨ (SessionFind.X86_64.calleeCode s).Contains q → code q
  read : ∀ q, privateArea l q → authority.read q ∧ canonical q = true
  write : ∀ q, l.stack.Contains q → authority.write q

theorem find_entry {g} (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (call : FieldCall prior s l .find base 25 code)
    (args : FindArgs s l) (data : Lookup (byteView s.mem) l i)
    (df : prior.flags.df = false) (host : FindHost l code g s) :
    SessionFind.X86_64.Entry g s := by
  obtain ⟨work,idReg,ep,root,tab,nv,ev,ni,ei,ci,ti⟩ := find_shape v data args
  obtain ⟨room,tableBound,_⟩ := lookup_areas v
  have fit : 64 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have ptr : s.regs.rsp = l.childSP := call.sp
  have sub (q) (h : (SessionFind.X86_64.stack s).Contains q) :=
    (Layout.frame_stack v).2 q (find_stack v a ptr q h)
  have lower : 64 ≤ (s.regs.rsp).toNat := by rw [ptr]; exact child_lower v fit
  have align : (s.regs.rsp).toNat % 16 = 8 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  rw [← work] at room
  rw [← root] at tableBound
  have ret := (return_area (s := s) v a ptr).1
  refine ⟨call.running,host.callerImage,host.calleeImage,host.callerCodeValid,host.calleeCodeValid,
    host.calleeBelow,host.separateCode,lower,align,call.forward.trans df,ret.1,room,nv,ev,
    tableBound,host.callerExecutable,host.calleeExecutable,?_,?_,?_,?_,?_,?_,?_,?_,
    host.returnCanonical,host.returnExecutable,host.returnSeparate⟩
  · exact fun q h => host.read q (.inr (.inr (.inl (ci q h))))
  · exact fun q h => host.read q (private_read (Layout.target_read v) q (ni q h))
  · exact fun q h => host.read q (private_read (Layout.endpoint_read v) q (ei q h))
  · exact fun q h => host.read q (.inr (.inl (ti q h)))
  · exact fun q h => host.read q (.inl (sub q h))
  · exact fun q h => host.write q (sub q h)
  · exact fun q h => host.read q (.inl (ret.2 q h))
  · intro q h
    have st := sub q h
    refine ⟨fun r => (sep.text q (host.image q (.inl r))).1 st,
      fun r => (sep.text q (host.image q (.inr r))).1 st,
      fun r => v.stackScratch q ⟨st,ci q r⟩,
      fun r => stack_read_disjoint v (Layout.target_read v) q ⟨st,ni q r⟩,
      fun r => v.stackState q ⟨st,ti q r⟩,?_,
      fun r => stack_read_disjoint v (Layout.endpoint_read v) q ⟨st,ei q r⟩⟩
    unfold SessionFind.X86_64.stack at h
    unfold returnSlot
    rw [ptr] at h ⊢
    exact stack_link_separate v fit h

end Discv5.SendMessage.X86_64
