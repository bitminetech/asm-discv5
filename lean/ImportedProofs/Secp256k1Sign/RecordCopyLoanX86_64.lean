import ImportedProofs.Secp256k1Sign.RecordBodyArgsX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address Region)
open Discv5.Copy.X86_64
open X86
open Crypto.X86_64 (byteView)

structure CopyLoan (g : Grants) (src dst : Region) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  live : s.ms = none
  df : s.flags.df = false
  text : (code s).Valid
  slot : (stack s).Valid
  separate : (code s).Disjoint dst
  returnSlot : (stack s).Disjoint dst
  aligned : s.regs.rsp.toNat % 16 = 8
  link : canonical (continuation s) = true
  outside : ¬ (code s).Contains (continuation s)
  executable : g.executable (continuation s)
  fetch : ∀ a, (code s).Contains a → g.executable a
  reads : ∀ a, src.Contains a → g.readable a
  stackRead : ∀ a, (stack s).Contains a → g.readable a
  writes : ∀ a, dst.Contains a → g.writable a

variable {g : Grants} {s : Cpu} {src dst : Region}

theorem CopyLoan.entry (loan : CopyLoan g src dst s)
    (read : Slice src (source s)) (write : Slice dst (destination s))
    (away : (source s).Disjoint (destination s)) : Entry g s :=
  ⟨loan.loaded,loan.live,loan.df,loan.text,read.valid,write.valid,loan.slot,away,
    fun a ha hb => loan.separate a ha (write.contained _ hb),
    fun a ha hb => loan.returnSlot a ha (write.contained _ hb),
    loan.aligned,loan.link,loan.outside,loan.executable,loan.fetch,
    fun a h => loan.reads a (read.contained a h),loan.stackRead,
    fun a h => loan.writes a (write.contained a h)⟩

end Discv5.RecordBuild.X86_64
