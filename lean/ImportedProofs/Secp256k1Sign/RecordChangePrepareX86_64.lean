import ImportedProofs.Secp256k1Sign.RecordChangeEntryAccessX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointAccessX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeBuildX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

variable {s : Cpu} {base : Val} {e : EntrySet.Entry} {req : Request}
variable {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32} {g : Grants}

theorem prepare_entry (pc : s.rip = base + 51) (live : s.ms = none)
    (tag : kind s = 5#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .entry)) = true)
    (apart : ∀ i < 48 + e.value.length, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (valid : e.Valid) (fields : EntryFields s.mem.read s.regs.rbx
      (s.mem.readSize .q (s.regs.rbx+16)) (s.mem.readSize .q (s.regs.rbx+40)) e)
    (forward : s.flags.df = false)
    (off : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (data : StateInput m s.regs.rbp x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (stable : Same (window s.mem.read s.regs.rbp) (stateAt m s.regs.rbp))
    (grant : EntryAccess.Grant g (s.mem.writeSize .q (s.regs.rsp - 8) (base + 96))
      ⟨base - BitVec.ofNat 64 (distance .entry),s.regs.rsp - 8,s.regs.rbp,base + 96,
        s.regs.rbx + 24,e.key.length,
        s.regs.rbx + 48,e.value.length⟩) :
    Incoming m x sk (toEntry s) ∧ Entry g (toEntry s) ∧
      input (toEntry s) = e := by
  obtain ⟨payload,len,val⟩ := entry_event pc live tag fall target apart valid fields
  obtain ⟨ip,back,root,ptr,_,valuePtr,_, sp,active,mem⟩ := enter_entry s base pc live (by rw [tag];decide) fall target
  have incoming : Incoming m x sk (toEntry s) := by
    constructor
    · rw [stateAddress,root];exact data
    · exact order
    · rw [stateAddress,root,mem]
      exact (outside_push s.mem _ (base + 96) _ off).trans stable
  have layout : EntryAccess.layout (toEntry s) =
      ⟨base - BitVec.ofNat 64 (distance .entry),s.regs.rsp - 8,s.regs.rbp,base + 96,
        s.regs.rbx + 24,e.key.length,
        s.regs.rbx + 48,e.value.length⟩ := by
    rw [sp] at back
    simp only [EntryAccess.layout,stateAddress,continuation,
      keyLoan,valueLoan,len,val,valuePtr,ip,back,root,ptr,sp]
  rw [← layout] at grant
  rw [← mem] at grant
  refine ⟨incoming,EntryAccess.establish grant incoming (by rw [payload];exact valid) active ?_,payload⟩
  obtain ⟨start,_,ok,_,df⟩ := dispatch_effect s base pc live fall
  rw [if_neg (show kind s ≠ 4#64 by rw [tag];decide)] at start
  let q := execute entryArgs (execute selectEvent s)
  obtain ⟨nextIP,_,_,running,_⟩ := entry_args _ ok
  have atSite : q.rip = base + BitVec.ofNat 64 (site .entry) := by
    unfold q
    rw [nextIP,start,BitVec.add_assoc];rfl
  rw [toEntry,call_effect .entry base q running atSite target]
  change q.flags.df = false
  have keep (z : Cpu) (live : z.ms = none) : (execute entryArgs z).flags.df = z.flags.df := by
    simp only [entryArgs,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .rdi .rbp live,step_lea .q .rsi _ (by exact live) rfl,
      step_mov_reg_mem .q .rdx _ (by exact live) rfl,step_lea .q .rcx _ (by exact live) rfl,
      step_mov_reg_mem .q .r8 _ (by exact live) rfl]
  exact (keep _ ok).trans (df.trans forward)

theorem prepare_endpoint (pc : s.rip = base + 51) (live : s.ms = none)
    (tag : kind s = 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .endpoint)) = true)
    (apart : ∀ i < 48, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (fields : EndpointFields s.mem.read (s.regs.rbx+16)
      (s.mem.readSize .q (s.regs.rbx+16+8#64)) (s.mem.readSize .q (s.regs.rbx+16)) req)
    (forward : s.flags.df = false)
    (off : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (data : StateInput m s.regs.rbp x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (stable : Same (window s.mem.read s.regs.rbp) (stateAt m s.regs.rbp))
    (grant : EndpointAccess.Grant g (s.mem.writeSize .q (s.regs.rsp - 8) (base + 70))
      ⟨base - BitVec.ofNat 64 (distance .endpoint),s.regs.rsp - 8,s.regs.rbp,base + 70,
        s.regs.rbx + 16⟩) :
    Incoming m x sk (toEndpoint s) ∧ SetEndpoint.X86_64.Entry g (toEndpoint s) ∧
      SetEndpoint.X86_64.requestedEntries (toEndpoint s) = req.writes := by
  obtain ⟨payload,_⟩ := endpoint_event pc live tag fall target apart fields
  obtain ⟨ip,back,root,ptr,sp,active,mem⟩ := enter_endpoint s base pc live tag fall target
  have incoming : Incoming m x sk (toEndpoint s) := by
    constructor
    · rw [stateAddress,root];exact data
    · exact order
    · rw [stateAddress,root,mem]
      exact (outside_push s.mem _ (base + 70) _ off).trans stable
  have layout : EndpointAccess.layout (toEndpoint s) =
      ⟨base - BitVec.ofNat 64 (distance .endpoint),s.regs.rsp - 8,s.regs.rbp,base + 70,
        s.regs.rbx + 16⟩ := by
    rw [sp] at back
    simp only [EndpointAccess.layout,SetEndpoint.X86_64.endpointRegion,SetEndpoint.X86_64.stateAddress,SetEndpoint.X86_64.continuation,
      ip,back,root,ptr,sp]
  rw [← layout] at grant
  rw [← mem] at grant
  refine ⟨incoming,EndpointAccess.establish grant incoming active ?_,payload⟩
  obtain ⟨start,_,ok,_,df⟩ := dispatch_effect s base pc live fall
  rw [if_pos tag] at start
  let q := execute endpointArgs (execute selectEvent s)
  obtain ⟨nextIP,_,_,running,_⟩ := endpoint_args _ ok
  have atSite : q.rip = base + BitVec.ofNat 64 (site .endpoint) := by
    unfold q
    rw [nextIP,start,BitVec.add_assoc];rfl
  rw [toEndpoint,call_effect .endpoint base q running atSite target]
  change q.flags.df = false
  have keep (z : Cpu) (live : z.ms = none) : (execute endpointArgs z).flags.df = z.flags.df := by
    simp only [endpointArgs,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .rdi .rbp live,step_lea .q .rsi _ (by exact live) rfl]
  exact (keep _ ok).trans (df.trans forward)

end Discv5.RecordChange.X86_64
