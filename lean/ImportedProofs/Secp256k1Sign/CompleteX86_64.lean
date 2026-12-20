import ImportedProofs.Secp256k1Sign.RestoredX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset pushedMemory)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants DataPermitted)
open Crypto.X86_64 (Environment Event savedReg byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned leave leave_effect)
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect)
open Discv5.Hash.X86_64 (writableStack digestOutput)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope privateStack)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5400000
set_option maxRecDepth 30000

variable {layout : LinkLayout} {s child prior before : Cpu} {outer : BorrowScope}
    {env : Environment outer} {a b : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {tick td tc te tf : Nat}
    {domain challenge ephemeral : Cpu}

variable {c : Nested false .linux (signAddress s.rip layout)} {out : Cpu}
    {next : Nat} {trace events : List Event}

attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

structure Post (outer : BorrowScope) (s final : Cpu) : Prop where
  pc : final.rip = returnPC s
  stackPointer : final.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, final.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : final.ms = none
  code : final.regs.get .rax = BitVec.ofNat 64 (status (reference (inputs s)))
  failure : (reference (inputs s)).toOption = none → ∀ i : Fin 64,
    final.mem.read (s.regs.get .r8 + BitVec.ofNat 64 i.val) =
      s.mem.read (s.regs.get .r8 + BitVec.ofNat 64 i.val)
  success : ∀ bytes, reference (inputs s) = .ok bytes → bytes.size = 64 ∧ ∀ i : Fin bytes.size,
    final.mem.read (s.regs.get .r8 + BitVec.ofNat 64 i.val) = bytes[i.val].toBitVec
  frame : ∀ p, outer.protected p → ¬ (stack s).Contains p → ¬ (output s).Contains p →
    final.mem.read p = s.mem.read p

def exitTrace (out : Cpu) := statusTrace out ++ parentTrace leave (translate out)

namespace Prefix

variable (h : Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf
    s domain challenge ephemeral before prior)
include h

variable (call : AtCall env layout s prior before a b sha keccak shaWord keccakWord tf next trace c)
include call

theorem finish (loader : SignLoader outer layout s a b) (tail : TailLoader outer layout s a)
    (image : loaded (chunks layout) s.rip s)
    (run : Scheduled c env (bodyTick layout prior next) events out) :
    ∃ final, LinkedSchedule (family s.rip layout) a env (bodyTick layout prior next + events.length)
      out (exitTrace out) final ∧ Post outer s final := by
  have post := run.2.1
  have pc := post.pc.trans call.issued.link
  have target : canonical (out.rip + 11#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact loader.exit
  have sp : out.regs.get .rsp = s.regs.get .rsp - 248#64 := by
    rw [post.stack,call.site.sp];bv_omega
  have frame := h.restored call loader tail run
  have launch : Launch layout s.rip prior (inputs s) c := call.issued
  obtain ⟨_,result,writes⟩ := (launch.resumed post).returned frame
  rw [(h.ready loader.entry loader.held).2.2.2] at writes
  have effect := status_effect out post.live target
  have mem : (translate out).mem = out.mem := by rw [effect]
  have link := frame.link
  have saved := frame.saved
  rw [mem] at link saved
  obtain ⟨branch,fallback,exit⟩ := tail_grants_from_entry post.live target sp tail.slots
  obtain ⟨actual,issued,returned,stackPointer,registers,code,live,kept⟩ :=
    scheduled_tail pc post.live target tail.target (h.code call loader tail image run) loader.code
      loader.rights loader.text branch fallback exit sp link saved env
      (bodyTick layout prior next + events.length) out.mem (KeepsBorrowed.refl _ _)
  let final := {execute leave (translate out) with mem := actual}
  have abi := leave_effect s (translate out) frame.live frame.target frame.stack frame.link frame.saved
  rw [abi.memory,mem] at writes
  refine ⟨final,issued,returned,stackPointer,registers,live,code.trans (abi.status.symm.trans result),?_,?_,?_⟩
  · intro failed i
    have hit := caller_region_contains_offset _ loader.entry.outputValid i.val i.isLt
    have held := loader.held.signature _ hit
    have old := read8_of_cell _ (writes.failure failed i)
    simp only [byteView_read] at old
    exact (kept _ (.inr held)).trans (old.trans (h.child_frame call loader _ (.inr held)
      (fun near => loader.entry.outputSeparate _ ⟨near,hit⟩)))
  · intro bytes ok
    obtain ⟨size,values⟩ := writes.success bytes ok
    refine ⟨size,?_⟩
    intro i
    have hit := caller_region_contains_offset _ loader.entry.outputValid i.val (by change i.val < 64;omega)
    have published := values i
    simp only [byteView_read] at published
    exact (kept _ (.inr (loader.held.signature _ hit))).trans published
  · intro p seen off apart
    exact (kept p seen).trans (h.preserved call loader run p seen off apart)

end Prefix
end Discv5.IDSign.X86_64
