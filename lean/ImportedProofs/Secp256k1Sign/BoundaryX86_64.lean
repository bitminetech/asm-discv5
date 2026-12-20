import ImportedProofs.Secp256k1Sign.ResidentX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.X86_64 (Environment Event DataByte)
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64.Linked (LinkedSchedule)
open Discv5.IDVerify.X86_64 (digestSetup narrowEnvironment)
open Discv5.Hash.X86_64 (scope Runs allEvents instructionBound AllowedEvent)
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000

def TimedDigest {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (caller : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32) (tick next : Nat)
    (before out : Cpu) (trace : List Event) : Prop :=
  let child := Edge.digest.enter layout base (execute digestSetup before)
  let start := tick + (hashCallerTrace layout before).length
  ∃ mem events, ∃ held : ∀ p, (scope child 155 (hashAddress layout base) sha keccak).protected p → outer.protected p,
    ∃ owned : ∀ p, (scope child 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p,
      LinkedSchedule (family base layout) caller env tick before (hashCallerTrace layout before) {child with mem := mem} ∧
      Runs (hashAddress layout base) sha keccak shaWord keccakWord {child with mem := mem} out 155
        (narrowEnvironment env held owned) start events ∧
      mem.readSize .q (child.regs.get .rsp) = base + 0x7b#64 ∧
      trace = allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events ∧
      next = start + trace.length ∧ trace.length ≤ instructionBound child ∧
      ∀ e ∈ trace, AllowedEvent outer e

variable {layout : LinkLayout} {s child prior before : Cpu} {outer : BorrowScope}
    {env : Environment outer} {a b : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {tick td tc te tf : Nat}
    {domain challenge ephemeral : Cpu}

theorem HashStage.timed
    (h : HashStage env s.rip layout a sha keccak shaWord keccakWord tf s before prior) :
    ∃ next trace, TimedDigest env s.rip layout a sha keccak shaWord keccakWord tf next before prior trace := by
  obtain ⟨m,events,held,owned,issue,run,link,bound,safe⟩ := h.run
  exact ⟨_,_,m,events,held,owned,issue,run,link,rfl,rfl,bound,safe⟩

structure SignLoader (outer : BorrowScope) (layout : LinkLayout) (s : Cpu) (a b : Authority) : Prop where
  entry : Buffers s
  images : SignImages s (signAddress s.rip layout) b
  grants : Grants s b
  held : Held outer s (signAddress s.rip layout)
  bounds : TextBounds (signAddress s.rip layout)
  code : CodeAuthority (chunks layout) s.rip a
  rights : ScopedAuthority outer a
  callee : ScopedAuthority outer b
  text : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (s.rip + BitVec.ofNat 64 i)
  spill : ∀ i < 8, let p := s.regs.get .rsp - 256#64 + BitVec.ofNat 64 i
    canonical p = true ∧ a.writable p
  target : canonical (signAddress s.rip layout) = true
  exit : canonical (s.rip + 153#64) = true

theorem Prefix.launch (h : Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf
    s domain challenge ephemeral before prior) (loader : SignLoader outer layout s a b) :
    ∃ next trace, ∃ c : Nested false .linux (signAddress s.rip layout),
      TimedDigest env s.rip layout a sha keccak shaWord keccakWord tf next before prior trace ∧
      LinkedSchedule (family s.rip layout) a env next prior (issueTrace layout prior) c.cpu ∧
      Crypto.Baseline.KeepsBorrowed outer (invoke layout prior).mem.read c.cpu.mem.read ∧
      c.authority = b ∧ Launch layout s.rip prior (inputs s) c ∧ Loan c outer := by
  obtain ⟨input,sp,key,out⟩ := h.ready loader.entry loader.held
  obtain ⟨next,trace,timed⟩ := h.hash.timed
  have data : DataGrants a setup prior := by
    simp only [setup,DataGrants]
    exact ⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,trivial⟩⟩⟩
  have spill : ∀ p, DataByte ⟨true,prior.regs.get .rsp - 8#64,8⟩ p →
      canonical p = true ∧ a.writable p := by
    rintro p ⟨i,hi,rfl⟩
    change i < 8 at hi
    change canonical (prior.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
      a.writable (prior.regs.get .rsp - 8#64 + BitVec.ofNat 64 i)
    rw [sp,BitVec.sub_sub]
    exact loader.spill i hi
  obtain ⟨child,issue,call,agree⟩ := issue_signer h.hash.pc h.hash.live h.hash.image loader.code
    loader.rights loader.text data spill loader.target loader.exit
    (loader.held.protection loader.entry sp key) input env next
  have resident := h.resident loader.entry loader.held loader.images loader.target agree
  obtain ⟨c,cpu,auth,launch,loan⟩ := call.launch issue loader.entry sp key out
    (h.hash.forward h.digest_call) loader.images loader.bounds resident loader.grants loader.held loader.callee
  exact ⟨next,trace,c,timed,cpu.symm ▸ issue,by rw [cpu];exact agree,auth,launch,loan⟩

end Discv5.IDSign.X86_64
