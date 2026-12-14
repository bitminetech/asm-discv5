import ImportedProofs.Discv5ENRDecode.X86LoadBytes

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

open Discv5.LoadBE.X86_64 (Entry Completed Granted Access Returns payload)
open Rlp.Reference (Record)

structure Loaded (base : Val) (layout : LinkLayout) (a : Authority) (e : Edge) (t u : Cpu)
    (n : Nat) (events : List Access) : Prop where
  call : LinkedReplay (family base layout) a t (edgeTrace e layout t) (e.enter layout base t)
  entry : Entry (loadGrants a) (e.enter layout base t) n
  run : Completed (e.enter layout base t) u events
  granted : ∀ event ∈ events, Granted (loadGrants a) (e.enter layout base t) n event
  length : events.length = 8 * n + 4
  live : u.ms = none
  pc : u.rip = base + BitVec.ofNat 64 (e.offset + 5)
  returns : Returns (e.enter layout base t) u
  memory : u.mem = (e.enter layout base t).mem
  value : u.regs.rax.toNat = Discv5.LoadBE.reference (payload (e.enter layout base t) n)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu}
  {e : Edge} {n : Nat} {ptr : Val}

variable {wire : ByteArray} {off extent : Nat} {row : Record} {events : List Access}

theorem IsLoad.invoke (k : IsLoad e) (h : ParseMapping base layout a s extent off wire)
    (m : LoadMapping base layout a s) (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (image : loaded (chunks layout) base t) (callee : loaded loadImage (loadBase base) t)
    (g : TableRights s a) (small : row.length ≤ 8)
    (src : t.regs.get .rdi = dataBase s off + BitVec.ofNat 64 row.offset)
    (count : t.regs.get .rsi = BitVec.ofNat 64 row.length)
    (p : Payload a t.mem (dataBase s off) wire)
    (w : WireRights s a base layout off wire)
    (valid : (dataBase s off).toNat + wire.size ≤ 2^64)
    (fit : row.offset + row.length ≤ wire.size) :
    ∃ u events, Loaded base layout a e t u row.length events ∧
      u.regs.rax.toNat = Discv5.LoadBE.reference (rowBytes wire row) := by
  let c := e.enter layout base t
  have ready := k.entry h.toClearRights m r pc image callee g small src count (p.readable valid fit)
  have verified := _root_.X86_64.discv5_load_be.equal
  obtain ⟨u, seen, ran, budget, _, _⟩ := verified.termination _ _ _ ready
  obtain ⟨back, _, live, save⟩ := verified.abi _ _ _ _ _ ready ran
  obtain ⟨bytes, _⟩ := verified.reference _ _ _ _ _ ready ran
  obtain ⟨access, frame⟩ := verified.memorySafety _ _ _ _ _ ready ran
  refine ⟨u, seen, ⟨k.enter h.toClearRights m r pc image, ready, ran, access, budget, live,
    back.trans (e.link _ _ _), save, frame, bytes⟩, bytes.trans ?_⟩
  apply congrArg Discv5.LoadBE.reference
  have address : c.regs.rdi = dataBase s off + BitVec.ofNat 64 row.offset := src
  change Discv5.LoadBE.X86_64.inputBytes c.mem c.regs.rdi row.length = _
  rw [address]
  exact (p.push h w r e).input fit

theorem Loaded.after (l : Loaded base layout a e t u n events)
    (r : ParseRegisters s t) : ParseRegisters s u := by
  have df := congrArg (fun flags : Flags => flags.df) l.returns.definedFlags
  have sp : u.regs.get .rsp = t.regs.get .rsp := l.returns.stack.trans (BitVec.sub_add_cancel _ _)
  have saved := l.returns.registers
  exact ⟨l.live, df.trans r.forward, sp.trans r.stack,
    (congrArg (fun regs : Regs => regs.rbx) saved).trans r.input,
    (congrArg (fun regs : Regs => regs.rbp) saved).trans r.scratch,
    (congrArg (fun regs : Regs => regs.r12) saved).trans r.output⟩

theorem Loaded.keeps_code (l : Loaded base layout a e t u n events)
    {chunks : List (Array UInt8)} {addr : Val} (code : Crypto.X86_64.Linked.CodeAuthority chunks addr a)
    (image : loaded chunks addr t) : loaded chunks addr u := by
  intro i inside
  rw [l.memory]
  exact l.call.keeps_code code image i inside

end Discv5.ENRDecode.X86_64
