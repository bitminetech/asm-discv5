import ImportedProofs.Secp256k1Sign.SavedX86_64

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

def bodyTick (layout : LinkLayout) (prior : Cpu) (next : Nat) :=
  next + (issueTrace layout prior).length

namespace Prefix

variable (h : Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf
    s domain challenge ephemeral before prior)
include h

variable (call : AtCall env layout s prior before a b sha keccak shaWord keccakWord tf next trace c)
include call

theorem child_frame (loader : SignLoader outer layout s a b) (p : Val) (held : outer.protected p)
    (off : ¬ (stack s).Contains p) :
    c.cpu.mem.read p = s.mem.read p :=
  (h.issue_read call loader p held (loader.entry.outside h.digest_call off).2.2.1).trans
    (h.outside loader.entry p held off)

theorem preserved (loader : SignLoader outer layout s a b)
    (run : Scheduled c env (bodyTick layout prior next) events out)
    (p : Val) (held : outer.protected p) (off : ¬ (stack s).Contains p)
    (apart : ¬ (output s).Contains p) :
    out.mem.read p = s.mem.read p := by
  have outside : ¬ (borrowScope false .linux (signAddress s.rip layout) c.cpu).exclusive p := by
    rintro (scratch | dst)
    · apply off
      have low := loader.entry.stackSize
      simp only [privateStack,stackRegion,call.site.sp,Region.Contains] at scratch
      simp only [stack,stackRegion,Region.Contains]
      bv_omega
    · rw [call.site.output_eq] at dst
      exact apart dst
  have same := read8_of_cell _ (run.2.2.1 _ held outside)
  simp only [byteView_read] at same
  exact same.trans (h.child_frame call loader p held off)

theorem code (loader : SignLoader outer layout s a b) (tail : TailLoader outer layout s a)
    (image : loaded (chunks layout) s.rip s)
    (run : Scheduled c env (bodyTick layout prior next) events out) :
    loaded (chunks layout) s.rip out := by
  intro i hi
  change UInt8.ofBitVec (out.mem.read (s.rip + BitVec.ofNat 64 i)) = _
  rw [h.preserved call loader run _ (loader.text i hi) (tail.apart i hi).1 (tail.apart i hi).2]
  exact image i hi

theorem restored (loader : SignLoader outer layout s a b) (tail : TailLoader outer layout s a)
    (run : Scheduled c env (bodyTick layout prior next) events out) :
    Frame s (translate out) := by
  have pc := run.2.1.pc.trans call.issued.link
  have target : canonical (out.rip + 11#64) = true := by
    rw [pc,BitVec.add_assoc]
    exact loader.exit
  apply run.frame h.live tail.target call.site.sp target (h.saved call loader tail)
  intro i hi
  refine ⟨(tail.saved i hi).1,?_⟩
  rintro (scratch | dst)
  · have low := loader.entry.stackSize
    simp only [privateStack,stackRegion,call.site.sp,savedBase,Region.Contains] at scratch
    bv_omega
  · rw [call.site.output_eq] at dst
    exact (tail.saved i hi).2 dst

end Prefix
end Discv5.IDSign.X86_64
