import ImportedProofs.Secp256k1Sign.RecordContentX86_64
import ImportedProofs.Secp256k1Sign.RecordHashed

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input}

open X86
open Discv5.Hash.X86_64
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)

variable {s t s' t' u : Cpu} {sha keccak : Address} {sh kw : UInt32}
    {seen seen' : List Event} {g : Grants} {a b : Crypto.Baseline.Authority} {events : List Observation}

def hashPC (l : LinkLayout) (base : Address) := base + BitVec.ofInt 64 (targetOffset l .digest)

theorem hash_link (l : LinkLayout) (base : Address) (s : Cpu) :
    let v := digestCall l base s
    v.mem.readSize .q (v.regs.get .rsp) = base + 187 := by
  exact Crypto.X86_64.read64_write64 _ _ _

structure HashRun (a : Crypto.Baseline.Authority) (l : LinkLayout) (base state work sha keccak : Address)
    (sh kw : UInt32) (x : Input) (s t : Cpu) (seen : List Event) : Prop where
  entry : Entry (hashPC l base) sha keccak sh kw (digestCall l base s) (content x).length a
  run : Completed (hashPC l base) sha keccak sh kw (digestCall l base s) t (content x).length seen
  bound : (allEvents (hashPC l base) sha keccak (digestCall l base s) (content x).length seen).length ≤
    instructionBound (digestCall l base s)
  source : (digestCall l base s).regs.rdi = work + 1408
  dst : (digestCall l base s).regs.rdx = work + 1776
  selected : (digestCall l base s).regs.rcx = 1
  top : (digestCall l base s).regs.rsp = work - 8
  written : Hashed state work x (byteView s.mem) (byteView t.mem)
  pc : t.rip = base + 187
  live : t.ms = none
  stack : t.regs.rsp = work
  stateReg : t.regs.rbx = state
  count : t.regs.rbp = BitVec.ofNat 64 (payload x).length
  rc : t.regs.rax = 0

theorem hash_run (body : AppendRun g l base state work .content x [] u s events)
    (fit : (payload x).length ≤ 233) (st : u.regs.rbx = state)
    (len : u.regs.rbp = BitVec.ofNat 64 (payload x).length)
    (slot : ReturnSpace state work s.regs.rsp)
    (room : HashSpace state work (writableStack (digestCall l base s)).Contains)
    (grant : Entry (hashPC l base) sha keccak sh kw (digestCall l base s) (content x).length a) :
    ∃ t seen, HashRun a l base state work sha keccak sh kw x s t seen := by
  obtain ⟨_,_,sp,stateReg,count,src,_,dst,select,mem,prior,buffer⟩ := body.digest fit slot
  obtain ⟨t,seen,run,live,pc,bound⟩ := _root_.X86_64.discv5_hash.equal.termination.1 _ _ _ _ _ _ _ _ grant
  obtain ⟨_,stack,saved,_⟩ := _root_.X86_64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ _ _ grant run
  have frame := (_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _ grant run).1
  obtain ⟨rc,value⟩ := digest_run grant run select fit buffer
  refine ⟨t,seen,grant,run,bound,src,dst,select,sp,?_,pc.trans (hash_link l base s),live,?_,
    (saved ⟨0,by decide⟩).trans (stateReg.trans st),
    (saved ⟨1,by decide⟩).trans (count.trans len),rc⟩
  · apply Hashed.before _ mem
    apply room.hashed fit prior
    · intro q outside away
      have h := frame q outside (by
        change ¬(⟨(digestCall l base s).regs.rdx,32⟩ : Crypto.Baseline.Region).Contains q
        rw [dst];exact away)
      simp only [byteView,Arm64.Memory.ofFn,h]
    · change AES128GHASH.RV64.octets _ (digestCall l base s).regs.rdx 32 = _ at value
      rw [dst] at value
      exact value
  · change t.regs.rsp = (digestCall l base s).regs.rsp + 8#64 at stack
    rw [stack,sp];bv_omega

theorem HashRun.public (one : HashRun a l base state work sha keccak sh kw x s t seen)
    (two : HashRun b l base state work sha keccak sh kw x s' t' seen') :
    allEvents (hashPC l base) sha keccak (digestCall l base s) (content x).length seen =
    allEvents (hashPC l base) sha keccak (digestCall l base s') (content x).length seen' := by
  apply _root_.X86_64.discv5_hash.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _ one.run two.run
  exact ⟨one.source.trans two.source.symm,one.dst.trans two.dst.symm,one.top.trans two.top.symm,
    (hash_link l base s).trans (hash_link l base s').symm,one.selected.trans two.selected.symm⟩

end Discv5.RecordBuild.X86_64
