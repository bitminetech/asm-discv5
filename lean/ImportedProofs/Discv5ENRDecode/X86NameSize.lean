import ImportedProofs.Discv5ENRDecode.X86PortBranch

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def tripleSize (t : Cpu) := checkSize t .rdx 3 .ne 115 2

theorem ScanState.triple_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 651#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : key.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at651.ops t) (tripleSize t) ∧
    ScanState s (tripleSize t) a off wire rows ∧ Dispatch base s (tripleSize t) off key value ∧
    (tripleSize t).rip = if key.length = 3 then base + 657#64 else base + 772#64 := by
  have run : Run a t Block.at651.ops (tripleSize t) :=
    run_size a t .rdx 3 .ne 115 2 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 772 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at651) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .rdx 3 115 2 _ bound args.keyArgs.width (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp

def fourSize (t : Cpu) := checkSize t .rdx 4 .ne 49 2

theorem ScanState.four_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 772#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : key.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at772.ops t) (fourSize t) ∧
    ScanState s (fourSize t) a off wire rows ∧ Dispatch base s (fourSize t) off key value ∧
    (fourSize t).rip = if key.length = 4 then base + 778#64 else base + 827#64 := by
  have run : Run a t Block.at772.ops (fourSize t) :=
    run_size a t .rdx 4 .ne 49 2 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 827 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at772) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .rdx 4 49 2 _ bound args.keyArgs.width (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp

def nineSize (t : Cpu) := checkSize t .rdx 9 .ne 53 2

theorem ScanState.nine_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 827#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : key.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at827.ops t) (nineSize t) ∧
    ScanState s (nineSize t) a off wire rows ∧ Dispatch base s (nineSize t) off key value ∧
    (nineSize t).rip = if key.length = 9 then base + 833#64 else base + 886#64 := by
  have run : Run a t Block.at827.ops (nineSize t) :=
    run_size a t .rdx 9 .ne 53 2 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at827) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .rdx 9 53 2 _ bound args.keyArgs.width (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp


end Discv5.ENRDecode.X86_64
