import ImportedProofs.Secp256k1Sign.RecordChangeRouteX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 4400000
set_option maxRecDepth 40000

structure Pointers (s t : Cpu) : Prop where
  root : t.regs.rbp = s.regs.rbp
  tmp : t.regs.r12 = s.regs.r12
  scratch : t.regs.r15 = s.regs.r15

theorem Pointers.trans {s t u : Cpu} (a : Pointers s t) (b : Pointers t u) : Pointers s u :=
  ⟨b.root.trans a.root,b.tmp.trans a.tmp,b.scratch.trans a.scratch⟩

theorem entry_pointers (s : Cpu) (live : s.ms = none) :
    Pointers s (execute entryArgs s) := by
  constructor
  all_goals simp only [entryArgs,execute,List.foldl_cons,List.foldl_nil]
  all_goals rw [move_effect _ .rdi .rbp live,step_lea .q .rsi _ (by exact live) rfl,
    step_mov_reg_mem .q .rdx _ (by exact live) rfl,step_lea .q .rcx _ (by exact live) rfl,
    step_mov_reg_mem .q .r8 _ (by exact live) rfl]
  all_goals simp [Ea.offset,Ea.addr,fromReg,Value.writeView,Regs.get,Regs.set]

theorem endpoint_pointers (s : Cpu) (live : s.ms = none) :
    Pointers s (execute endpointArgs s) := by
  constructor
  all_goals simp only [endpointArgs,execute,List.foldl_cons,List.foldl_nil]
  all_goals rw [move_effect _ .rdi .rbp live,step_lea .q .rsi _ (by exact live) rfl]
  all_goals simp [Ea.offset,fromReg,Value.writeView,Regs.get,Regs.set]

attribute [local irreducible] execute step

theorem entry_keeps (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (event : kind s ≠ 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .entry)) = true) :
    Pointers s (toEntry s) := by
  obtain ⟨ip,mem,ok,regs,_⟩ := dispatch_effect s base pc live fall
  rw [if_neg event] at ip
  let q := execute entryArgs (execute selectEvent s)
  obtain ⟨nextIP,memory,stack,active,root,ptr,n,data,k⟩ := entry_args _ ok
  rw [regs] at root ptr stack data
  rw [regs,mem] at n k
  have atSite : q.rip = base + BitVec.ofNat 64 (site .entry) := by
    unfold q
    rw [nextIP,ip,BitVec.add_assoc];rfl
  rw [toEntry,call_effect .entry base q active atSite target]
  have hold := entry_pointers (execute selectEvent s) ok
  exact Pointers.trans (t := execute selectEvent s) ⟨congrArg Regs.rbp regs,congrArg Regs.r12 regs,
    congrArg Regs.r15 regs⟩ ⟨hold.root,hold.tmp,hold.scratch⟩

theorem endpoint_keeps (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (event : kind s = 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .endpoint)) = true) :
    Pointers s (toEndpoint s) := by
  obtain ⟨ip,mem,ok,regs,_⟩ := dispatch_effect s base pc live fall
  rw [if_pos event] at ip
  let q := execute endpointArgs (execute selectEvent s)
  obtain ⟨nextIP,memory,stack,active,root,ptr⟩ := endpoint_args _ ok
  rw [regs] at root ptr stack
  have atSite : q.rip = base + BitVec.ofNat 64 (site .endpoint) := by
    unfold q
    rw [nextIP,ip,BitVec.add_assoc];rfl
  rw [toEndpoint,call_effect .endpoint base q active atSite target]
  have hold := endpoint_pointers (execute selectEvent s) ok
  exact Pointers.trans (t := execute selectEvent s) ⟨congrArg Regs.rbp regs,congrArg Regs.r12 regs,
    congrArg Regs.r15 regs⟩ ⟨hold.root,hold.tmp,hold.scratch⟩

end Discv5.RecordChange.X86_64
