import ImportedProofs.Secp256k1Sign.RecordSeedX86_64
import Equal.Discv5CopyX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write)
open Discv5.Copy.X86_64
open private Discv5.Copy.X86_64.canonical_run from Equal.Discv5CopyX86_64

set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

theorem copy_read (m : Mem) (p : Val) (n : Nat) :
    readBytes m p n = Copy.ARM64.readBytes (byteView m) p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [readBytes,Copy.ARM64.readBytes,ih];rfl

theorem copy_write (m : Mem) (p : Val) (bs : Bytes) :
    byteView (writeBytes m p bs) = (byteView m).writeBytes p bs := by
  induction bs generalizing m p with
  | nil => rfl
  | cons b bs ih => rw [writeBytes,ih,byteView_write,Arm64.Memory.writeBytes]; rfl

structure Transfer (g : Grants) (s t : Cpu) (bs : Bytes) (events : List Observation) : Prop where
  admitted : Entry g s
  call : Completed s t events
  steps : events.length = bs.length + 4
  safe : ∀ ev ∈ events, Granted g s ev
  writes : byteView t.mem = (byteView s.mem).writeBytes s.regs.rdi bs
  next : t.regs.rax = s.regs.rdi + BitVec.ofNat 64 bs.length
  pc : t.rip = continuation s
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp + 8
  state : t.regs.rbx = s.regs.rbx
  count : t.regs.rbp = s.regs.rbp
  recordBase : t.regs.r12 = s.regs.r12
  frame : kept t = kept s

theorem transfer {g : Grants} {s : Cpu} {bs : Bytes} (grant : Entry g s) (len : s.regs.rdx.toNat = bs.length)
    (src : Buffer (byteView s.mem) s.regs.rsi bs) :
    ∃ t events, Transfer g s t bs events := by
  obtain ⟨t,events,call,live,bound⟩ := (_root_.X86_64.discv5_copy.equal.termination g s grant).1
  have safe := _root_.X86_64.discv5_copy.equal.memorySafety g s t events grant call
  obtain ⟨frame,stack,pc⟩ := _root_.X86_64.discv5_copy.equal.abi g s t events grant call
  have run := (Discv5.Copy.X86_64.canonical_run grant call).1
  have cursor := (_root_.X86_64.discv5_copy.equal.reference g s t events grant call).2
  rw [len] at bound
  refine ⟨t,events,grant,call,bound,safe.1,?_,?_,pc,live,stack,?_,?_,?_,frame⟩
  · rw [run,afterCall]
    change byteView (writeBytes _ _ _) = _
    rw [copy_write,copy_read,len,show Copy.ARM64.readBytes (byteView s.mem) s.regs.rsi bs.length = bs from src]
  · rw [cursor,← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  all_goals rw [run];rfl

theorem Transfer.public {g h : Grants} {s t u v : Cpu} {a b : Bytes} {xs ys : List Observation}
    (first : Transfer g s u a xs) (second : Transfer h t v b ys) (eq : PublicEq s t) :
    xs = ys := (_root_.X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _
      first.admitted second.admitted eq first.call second.call).1

end Discv5.RecordBuild.X86_64
