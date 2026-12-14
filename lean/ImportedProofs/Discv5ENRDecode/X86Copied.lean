import ImportedProofs.Discv5ENRDecode.X86CopyEntry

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64
open Discv5.Bucket.X86_64 (offset_in)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {e : Edge} {src dst : Val} {n : Nat}

structure Copied (base : Val) (layout : LinkLayout) (a : Authority) (e : Edge) (t u : Cpu)
    (src dst : Val) (n : Nat) (events : List Observation) : Prop where
  call : LinkedReplay (family base layout) a t (edgeTrace e layout t) (e.enter layout base t)
  entry : Entry (copyGrants a) (e.enter layout base t)
  run : Completed (e.enter layout base t) u events
  granted : ∀ event ∈ events, Granted (copyGrants a) (e.enter layout base t) event
  length : events.length = n + 4
  live : u.ms = none
  pc : u.rip = base + BitVec.ofNat 64 (e.offset + 5)
  saved : kept u = kept (e.enter layout base t)
  stack : u.regs.rsp = t.regs.rsp
  memory : ∀ p, ¬(Region.mk dst n).Contains p → u.mem.read p = (e.enter layout base t).mem.read p
  bytes : readBytes u.mem dst n = readBytes (e.enter layout base t).mem src n
  area : destination (e.enter layout base t) = ⟨dst, n⟩

theorem IsCopy.invoke (k : IsCopy e) (h : ClearRights base layout a s)
    (m : CopyMapping base layout a s) (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (image : loaded (chunks layout) base t) (callee : loaded copyImage (copyBase base) t)
    (toPtr : t.regs.get .rdi = dst) (fromPtr : t.regs.get .rsi = src)
    (count : (t.regs.get .rdx).toNat = n) (area : CopySlice base a s src dst n) :
    ∃ u events, Copied base layout a e t u src dst n events := by
  let c := e.enter layout base t
  have ready := k.entry h m r pc image callee toPtr fromPtr count area
  have verified := _root_.X86_64.discv5_copy.equal
  obtain ⟨u, events, run, live, len⟩ := verified.termination _ _ ready |>.1
  obtain ⟨save, sp, back⟩ := verified.abi _ _ _ _ ready run
  obtain ⟨granted, same⟩ := verified.memorySafety _ _ _ _ ready run
  have copied := (verified.reference _ _ _ _ ready run).1
  have size : c.regs.rdx.toNat = n := count
  have dest : c.regs.rdi = dst := toPtr
  have input : c.regs.rsi = src := fromPtr
  have output : destination c = ⟨dst, n⟩ := by rw [destination, dest, size]
  rw [size] at len
  rw [output] at same
  rw [dest, input, size] at copied
  exact ⟨u, events, k.enter h m r pc image, ready, run, granted, len, live, back.trans (e.link _ _ _),
    save, sp.trans (BitVec.sub_add_cancel _ _), same, copied, output⟩

variable {events : List Observation}

theorem Copied.after (c : Copied base layout a e t u src dst n events) (r : ParseRegisters s t) :
    ParseRegisters s u := by
  have df := congrArg (fun z : Cpu => z.flags.df) c.saved
  exact ⟨c.live, df.trans r.forward, c.stack.trans r.stack,
    (congrArg (fun z : Cpu => z.regs.rbx) c.saved).trans r.input,
    (congrArg (fun z : Cpu => z.regs.rbp) c.saved).trans r.scratch,
    (congrArg (fun z : Cpu => z.regs.r12) c.saved).trans r.output⟩

end Discv5.ENRDecode.X86_64
