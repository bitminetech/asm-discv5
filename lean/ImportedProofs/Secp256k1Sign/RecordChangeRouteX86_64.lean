import ImportedProofs.Secp256k1Sign.RecordChangeSelectX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 12000000
set_option maxRecDepth 36000

open Crypto.X86_64 (read64_write64)

attribute [local irreducible] execute step

def toEndpoint (s : Cpu) := step (branch .endpoint) (execute endpointArgs (execute selectEvent s))

theorem enter_endpoint (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (event : kind s = 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .endpoint)) = true) :
    let t := toEndpoint s
    t.rip = base - BitVec.ofNat 64 (distance .endpoint) ∧ t.mem.readSize .q t.regs.rsp = base + 70 ∧
    t.regs.rdi = s.regs.rbp ∧ t.regs.rsi = s.regs.rbx + 16 ∧
    t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (base + 70) := by
  obtain ⟨ip,mem,ok,regs,_⟩ := dispatch_effect s base pc live fall
  rw [if_pos event] at ip
  let q := execute endpointArgs (execute selectEvent s)
  obtain ⟨nextIP,memory,stack,active,root,ptr⟩ := endpoint_args _ ok
  rw [regs] at root ptr stack
  have atSite : q.rip = base + BitVec.ofNat 64 (site .endpoint) := by
    unfold q
    rw [nextIP,ip,BitVec.add_assoc];rfl
  rw [toEndpoint,call_effect .endpoint base q active atSite target]
  refine ⟨rfl,?_,root,ptr,congrArg (· - 8) stack,active,?_⟩
  · change (q.mem.writeSize .q (q.regs.rsp - 8) (base + 70)).readSize .q (q.regs.rsp - 8) = _
    rw [read64_write64]
  · change q.mem.writeSize .q (q.regs.rsp - 8) (base + 70) = _
    rw [memory,mem,stack]

def toEntry (s : Cpu) := step (branch .entry) (execute entryArgs (execute selectEvent s))

theorem enter_entry (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (event : kind s ≠ 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .entry)) = true) :
    let t := toEntry s
    t.rip = base - BitVec.ofNat 64 (distance .entry) ∧ t.mem.readSize .q t.regs.rsp = base + 96 ∧
    t.regs.rdi = s.regs.rbp ∧ t.regs.rsi = s.regs.rbx + 24 ∧
    t.regs.rdx = s.mem.readSize .q (s.regs.rbx + 16) ∧ t.regs.rcx = s.regs.rbx + 48 ∧
    t.regs.r8 = s.mem.readSize .q (s.regs.rbx + 40) ∧
    t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (base + 96) := by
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
  refine ⟨rfl,?_,root,ptr,n,data,k,congrArg (· - 8) stack,active,?_⟩
  · change (q.mem.writeSize .q (q.regs.rsp - 8) (base + 96)).readSize .q (q.regs.rsp - 8) = _
    rw [read64_write64]
  · change q.mem.writeSize .q (q.regs.rsp - 8) (base + 96) = _
    rw [memory,mem,stack]

end Discv5.RecordChange.X86_64
