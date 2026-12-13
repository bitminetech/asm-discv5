import Proofs.Discv5IDVerifyARM64CopyRun

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address SystemFrame keepPlatformRegister)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
attribute [local irreducible] runDecoded

structure Body (initial current : State) : Prop where
  live : current.status = .Running
  sp : current.sp = initial.sp - 288#64
  key : current.readReg64 .x19 = initial.readReg64 .x0
  header : current.readReg64 .x20 = initial.readReg64 .x2
  challenge : current.readReg64 .x21 = initial.readReg64 .x1
  ephemeral : current.readReg64 .x22 = initial.readReg64 .x2 + 160#64
  destination : current.readReg64 .x23 = initial.readReg64 .x3
  output : current.readReg64 .x24 = initial.readReg64 .x4
  savedCells : ∀ p, (saved initial).Contains p → current.mem.cells p = (frameMem initial 96).cells p
  exterior : ∀ p, ¬ (localFrame initial).Contains p → current.mem.cells p = initial.mem.cells p
  permissions : ∀ p, current.mem.perm p = initial.mem.perm p
  readable : ∀ p n, initial.mem.canRead p n = true → current.mem.canRead p n = true
  platform : SystemFrame initial current

theorem Body.outside {layout : LinkLayout} {initial current : State} (body : Body initial current)
    (entry : CallerEntry layout initial) (p : BitVec 64) (outside : ¬ (stack initial).Contains p) :
    current.mem.cells p = initial.mem.cells p := by
  obtain ⟨_, subset, _⟩ := stackWindow entry 0 288 (by decide)
  exact body.exterior p (fun hp => outside (subset p (by simpa only [BitVec.add_zero] using hp)))

theorem copy_kept {s t : State} (kept : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s)
    (r : BitVec 5) (keeps : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have value := congrArg (fun st : State => st.readReg64 (.gpr r)) kept
  have excluded : ¬ (r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5) := by
    rintro (z | o | t | th)
    · exact keeps.1 z
    · exact keeps.2.1 o
    · exact keeps.2.2.1 t
    · exact keeps.2.2.2 th
  simpa only [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read, if_neg excluded] using value

private theorem written_readable (m : Memory) (start : BitVec 64) (data : List (BitVec 8))
    (p : BitVec 64) (n : Nat) (granted : m.canRead p n = true) :
    (m.writeBytes start data).canRead p n = true := by
  induction data generalizing m start with
  | nil => exact granted
  | cons byte rest ih =>
    exact ih (m.write8 start byte) (start + 1#64) (canRead_write8 _ _ _ _ _ granted)

theorem copy_readable {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (done : Discv5.Copy.ARM64.Completed s t trace)
    (p : BitVec 64) (n : Nat) (granted : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  obtain ⟨out, replay, returned, kept, memory, _⟩ := Discv5.Copy.ARM64.wholeCall entry.cursor rfl
  have completed : Discv5.Copy.ARM64.Completed s out _ :=
    ⟨replay, returned, (Discv5.Copy.ARM64.kept_status kept).trans entry.cursor.live.running⟩
  obtain ⟨_, _, _, _, _, _, same, _⟩ := _root_.ARM64.discv5_copy.equal.termination s entry
  have eq := (same _ _ done).1.trans (same _ _ completed).1.symm
  rw [eq, memory]
  exact written_readable _ _ _ _ _ granted

private theorem copy_platform {s t : State}
    (kept : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s) : SystemFrame s t := by
  have vectors := congrArg State.vregs kept
  have fp := congrArg State.fpsr kept
  have tls := congrArg State.tpidrEl0 kept
  refine ⟨?_, vectors, fp, tls⟩
  intro reg preserve
  have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp preserve)
  subst reg
  exact copy_kept kept 18 (by decide)

theorem preserve_body_after_copy {initial s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (before : Body initial s) (entry : Discv5.Copy.ARM64.Entry s)
    (done : Discv5.Copy.ARM64.Completed s t trace)
    (owned : ∀ p, Within (s.readReg64 .x0) (Discv5.Copy.ARM64.size s) p → (localFrame initial).Contains p)
    (savedOutside : ∀ p, (saved initial).Contains p →
      ¬ Within (s.readReg64 .x0) (Discv5.Copy.ARM64.size s) p) :
    Body initial t := by
  have kept := (_root_.ARM64.discv5_copy.equal.abi s t trace entry done).2
  have safe := (_root_.ARM64.discv5_copy.equal.memorySafety s t trace entry done).2
  have sameSp := congrArg State.sp kept
  change t.sp = s.sp at sameSp
  exact ⟨done.2.2, sameSp.trans before.sp,
    (copy_kept kept 19 (by decide)).trans before.key,
    (copy_kept kept 20 (by decide)).trans before.header,
    (copy_kept kept 21 (by decide)).trans before.challenge,
    (copy_kept kept 22 (by decide)).trans before.ephemeral,
    (copy_kept kept 23 (by decide)).trans before.destination,
    (copy_kept kept 24 (by decide)).trans before.output,
    (fun p hp => (safe.1 p (savedOutside p hp)).trans (before.savedCells p hp)),
    fun p out => (safe.1 p (fun placed => out (owned p placed))).trans (before.exterior p out),
    fun p => (safe.2 p).trans (before.permissions p),
    fun p n granted => copy_readable entry done p n (before.readable p n granted),
    before.platform.trans (copy_platform kept)⟩

theorem memoryCanWrite {m n : Memory} (permissions : ∀ p, m.perm p = n.perm p)
    {p : BitVec 64} {width : Nat} (granted : n.canWrite p width = true) :
    m.canWrite p width = true := by
  unfold Memory.canWrite at granted ⊢
  rw [allPerm_true_iff] at granted ⊢
  intro i hi
  rw [permissions]
  exact granted i hi

private theorem read_grant {layout : LinkLayout} {initial current : State}
    (entry : CallerEntry layout initial) (before : Body initial current)
    (r : Region) (input : Readable initial.mem r) (separate : (stack initial).Disjoint r) :
    current.mem.canRead r.base r.bytes = true := by
  have cells : CellsOnRange current.mem initial.mem r.base r.bytes := by
    intro i hi
    apply before.outside entry
    intro mem
    exact separate _ ⟨mem, caller_region_contains_offset r input.valid i hi⟩
  rw [canRead_cells_eq _ _ _ _ cells]
  have grant := caller_region_read initial.mem r input.valid input.bytes 0 r.bytes (by simp)
  simpa only [BitVec.add_zero] using grant

theorem body_copy {layout : LinkLayout} {initial child : State} (entry : CallerEntry layout initial)
    (before : Body initial child) (atCopy : child.pc = copyAddress initial.pc)
    (dstOff : Nat) (source : Region) (fit : dstOff + source.bytes ≤ 288)
    (dst : child.readReg64 .x0 = initial.sp - 288#64 + BitVec.ofNat 64 dstOff)
    (src : child.readReg64 .x1 = source.base) (len : Discv5.Copy.ARM64.size child = source.bytes)
    (sourceGrant : Readable initial.mem source) (sourceSeparate : (stack initial).Disjoint source)
    {offset : Nat} {op : Instr}
    (returned : child.readReg64 .lr = initial.pc + BitVec.ofNat 64 offset) (withinWrapper : offset < 188)
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op) :
    Discv5.Copy.ARM64.Entry child := by
  let target : Region := ⟨initial.sp - 288#64 + BitVec.ofNat 64 dstOff, source.bytes⟩
  obtain ⟨valid, owned, _⟩ := stackWindow entry dstOff source.bytes fit
  have inside (p : BitVec 64) (hit : Within (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) p) :
      (stack initial).Contains p := by
    rw [dst, len] at hit
    exact owned p (Discv5.Hash.ARM64.region_of_within target valid hit)
  have returning := resume_fetch (layout := layout) (base := initial.pc) (offset := offset)
    (returnPC := child.readReg64 .lr) (m := child.mem)
    (by rw [returned, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    checked (entry.wrapperPreserved (before.outside entry))
  have stackAligned := stackRegion_aligned initial.sp 288 entry.alignment (by decide)
    (Nat.le_trans (by decide : 288 ≤ 2144) entry.stackSize)
  refine ⟨⟨⟨?_, before.live, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atCopy]
    exact copyCodeLoaded entry (before.outside entry)
  · change ¬ Within child.pc 48 (child.readReg64 .lr)
    rw [atCopy, returned]
    rintro ⟨i, small, hit⟩
    have dist := congrArg (fun p => p - initial.pc) hit
    change initial.pc + BitVec.ofNat 64 offset - initial.pc =
      copyAddress initial.pc + BitVec.ofNat 64 i - initial.pc at dist
    have distance : copyAddress initial.pc + BitVec.ofNat 64 i - initial.pc =
        BitVec.ofNat 64 i - 0x1330#64 := by
      unfold copyAddress
      bv_decide
    rw [address_delta, distance] at dist
    have numeric := congrArg BitVec.toNat dist
    simp only [BitVec.toNat_ofNat, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (show offset < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at numeric
    change offset = (2 ^ 64 - 4912 + i) % 2 ^ 64 at numeric
    have noWrap : 2 ^ 64 - 4912 + i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt noWrap] at numeric
    omega
  · change child.mem.canWrite (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) = true
    rw [dst, len]
    apply memoryCanWrite before.permissions
    have granted := caller_region_write initial.mem target valid
      (fun p hp => entry.stackGrant.writes p (owned p hp)) 0 source.bytes (Nat.zero_add _).le
    simpa only [target, BitVec.add_zero] using granted
  · change child.mem.canRead (child.readReg64 .x1) (Discv5.Copy.ARM64.size child) = true
    rw [src, len]
    exact read_grant entry before source sourceGrant sourceSeparate
  · intro p code dest
    rw [atCopy] at code
    exact entry.copySeparate p ⟨inside p dest, Discv5.Hash.ARM64.region_of_within (copyCode initial)
      entry.copyValid code⟩
  · intro p origin dest
    rw [src, len] at origin
    exact sourceSeparate p ⟨inside p dest, Discv5.Hash.ARM64.region_of_within source sourceGrant.valid origin⟩
  · rw [atCopy]
    exact entry.copyValid
  · change (⟨child.readReg64 .x1, Discv5.Copy.ARM64.size child⟩ : Region).Valid
    rw [src, len]
    exact sourceGrant.valid
  · change (⟨child.readReg64 .x0, Discv5.Copy.ARM64.size child⟩ : Region).Valid
    rw [dst, len]
    exact valid
  · rw [before.sp]
    exact stackAligned
  · change (child.readReg64 .lr).toNat % 4 = 0
    unfold Program.fetchMem at returning
    split at returning
    · contradiction
    · split at returning
      · contradiction
      · rename_i aligned
        exact Classical.not_not.mp aligned
  · exact fetchMem_some_canExec _ _ _ _ returning

theorem savedWindow (s : State) :
    saved s = Crypto.HMACSHA256.regionSlice (stack s) 2048 96 :=
  (Crypto.HMACSHA256.stackRegion_slice s.sp 2144 2048 96 (by decide)).symm

private theorem payloadDisjointSaved {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (offset count : Nat) (fit : offset + count ≤ 192) :
    (⟨s.sp - 288#64 + BitVec.ofNat 64 offset, count⟩ : Region).Disjoint (saved s) := by
  have savedSlice : saved s = Crypto.HMACSHA256.regionSlice (localFrame s) 192 96 :=
    (Crypto.HMACSHA256.stackRegion_slice s.sp 288 192 96 (by decide)).symm
  have valid := Crypto.HMACSHA256.stackRegion_valid s.sp 288
    (Nat.le_trans (by decide : 288 ≤ 2144) entry.stackSize)
  rw [savedSlice]
  exact Crypto.HMACSHA256.regionSlices_disjoint _ offset count 192 96 valid fit (by change 192 + 96 ≤ 288; decide)

inductive PayloadSite
  | challenge | ephemeral | destination

def PayloadSite.call : PayloadSite → Call
  | .challenge => .challenge
  | .ephemeral => .ephemeral
  | .destination => .destination

def PayloadSite.reg : PayloadSite → BitVec 5
  | .challenge => 21
  | .ephemeral => 22
  | .destination => 23

def PayloadSite.width : PayloadSite → Nat
  | .challenge => 63
  | .ephemeral => 33
  | .destination => 32

def PayloadSite.position : PayloadSite → Nat
  | .challenge => 27
  | .ephemeral => 90
  | .destination => 123

def PayloadSite.offset (site : PayloadSite) : Nat := site.call.offset - 8

def PayloadSite.resume (site : PayloadSite) : Nat := site.call.offset + 4

def PayloadSite.next : PayloadSite → Instr
  | .challenge => mov .x1 .x22
  | .ephemeral => mov .x1 .x23
  | .destination => address .x0 .sp 0

def PayloadSite.source (site : PayloadSite) (s : State) : Region :=
  match site with
  | .challenge => callerChallenge s
  | .ephemeral => ⟨s.readReg64 .x2 + 160, 33⟩
  | .destination => callerDestination s

def PayloadSite.setup (site : PayloadSite) : List Instr :=
  [mov .x1 (.gpr site.reg), .moveWide .W64 .MOVZ .x2 (BitVec.ofNat 16 site.width) 0]

def PayloadSite.prepared (site : PayloadSite) (s : State) : State :=
  copySetup s (.gpr site.reg) (BitVec.ofNat 16 site.width)

def PayloadSite.child (site : PayloadSite) (layout : LinkLayout) (initial s : State) : State :=
  Call.child layout initial.pc site.call (site.prepared s)

theorem PayloadSite.decoded (site : PayloadSite) (layout : LinkLayout) :
    Crypto.Poly1305.ARM64.checkStraightLine (image layout) site.offset site.setup = true ∧
    Crypto.Poly1305.ARM64.decodeAt (image layout) site.resume = some site.next := by
  cases layout <;> cases site <;> decide +kernel

private theorem PayloadSite.sourceBytes (site : PayloadSite) (s : State) :
    (site.source s).bytes = site.width := by cases site <;> rfl

private theorem PayloadSite.sourceGrant (site : PayloadSite) {layout : LinkLayout} {s : State}
    (entry : CallerEntry layout s) : Readable s.mem (site.source s) ∧
      (stack s).Disjoint (site.source s) := by
  cases site with
  | challenge => exact ⟨entry.challengeGrant, entry.challengeSeparate⟩
  | destination => exact ⟨entry.destinationGrant, entry.destinationSeparate⟩
  | ephemeral =>
    let source : Region := Crypto.HMACSHA256.regionSlice (callerHeader s) 160 33
    have bound : 160 + 33 ≤ (callerHeader s).bytes := by change 160 + 33 ≤ 1064; decide
    have inside := Crypto.HMACSHA256.regionSlice_inside (callerHeader s) 160 33 entry.headerGrant.valid bound
    have valid := Crypto.HMACSHA256.regionSlice_valid (callerHeader s) 160 33 entry.headerGrant.valid bound
    exact ⟨⟨valid, fun p hp => entry.headerGrant.bytes p (inside p hp)⟩,
      fun p conflict => entry.headerSeparate p ⟨conflict.1, inside p conflict.2⟩⟩

private theorem PayloadSite.childBody (site : PayloadSite) (layout : LinkLayout) {initial s : State}
    (body : Body initial s) : Body initial (site.child layout initial s) := by
  have prepare : SystemFrame s (site.prepared s) := copy_setup_platform s site.reg _
  have branch := call_platform layout initial.pc site.call (site.prepared s)
  have h := (body.platform.trans prepare).trans branch
  cases site <;> exact ⟨body.live, body.sp, body.key, body.header, body.challenge,
    body.ephemeral, body.destination, body.output, body.savedCells, body.exterior, body.permissions, body.readable, h⟩

theorem PayloadSite.registers (site : PayloadSite) (layout : LinkLayout) {initial s : State}
    (body : Body initial s) (pc : s.pc = initial.pc + BitVec.ofNat 64 site.offset) :
    let child := site.child layout initial s
    (site.prepared s).pc = initial.pc + BitVec.ofNat 64 site.call.offset ∧
    child.pc = copyAddress initial.pc ∧ child.readReg64 .lr = initial.pc + BitVec.ofNat 64 site.resume ∧
    child.readReg64 .x0 = s.readReg64 .x0 ∧ child.readReg64 .x1 = (site.source initial).base ∧
    Discv5.Copy.ARM64.size child = site.width := by
  cases site <;>
    refine ⟨?_, rfl, ?_, rfl, ?_, rfl⟩
  all_goals
    first
    | change s.readReg64 .x21 = _
      exact body.challenge
    | change s.readReg64 .x22 = _
      exact body.ephemeral
    | change s.readReg64 .x23 = _
      exact body.destination
    | change s.pc + 8#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    | change s.pc + 8#64 + 4#64 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl

def PayloadSite.physical (site : PayloadSite) (layout : LinkLayout) (initial s : State)
    (trace : List Discv5.Copy.ARM64.Observation) : List InstructionObservation :=
  decodedEvents site.setup s ++
    [instructionObservation (site.call.instruction layout) (site.prepared s)] ++
    CopyObservation.physical (initial.sp - 288#64) (initial.pc + BitVec.ofNat 64 site.resume) trace

theorem PayloadSite.run (site : PayloadSite) {layout : LinkLayout} {initial s : State}
    (entry : CallerEntry layout initial) (body : Body initial s)
    (pc : s.pc = initial.pc + BitVec.ofNat 64 site.offset)
    (cursor : s.readReg64 .x0 = initial.sp - 288#64 + BitVec.ofNat 64 site.position) :
    ∃ (out : State) (trace : List Discv5.Copy.ARM64.Observation),
      Discv5.Copy.ARM64.Completed (site.child layout initial s) out trace ∧
      BoundedTrace (program initial.pc layout) s out (3 + 5 * site.width + 4)
        (callScope layout initial) ∧ Body initial out ∧
      out.pc = initial.pc + BitVec.ofNat 64 site.resume ∧
      out.readReg64 .x0 = initial.sp - 288#64 + BitVec.ofNat 64 (site.position + site.width) ∧
      octets out.mem (initial.sp - 288#64 + BitVec.ofNat 64 site.position) site.width =
        octets initial.mem (site.source initial).base site.width ∧
      (∀ p, ¬ Within (initial.sp - 288#64 + BitVec.ofNat 64 site.position) site.width p →
        out.mem.cells p = s.mem.cells p) ∧
      Discv5.Copy.ARM64.Entry (site.child layout initial s) ∧
      FetchedTrace (program initial.pc layout) s (site.physical layout initial s trace) out := by
  let child := site.child layout initial s
  let origin := site.source initial
  have childBody := site.childBody layout body
  obtain ⟨preparedPC, atCopy, link, dest, source, count⟩ := site.registers layout body pc
  have dst := dest.trans cursor
  obtain ⟨grant, apart⟩ := site.sourceGrant entry
  have sourceBytes := site.sourceBytes initial
  have fit : site.position + site.width ≤ 288 := by cases site <;> decide +kernel
  have ret : site.resume < 188 := by cases site <;> decide +kernel
  have admitted := body_copy entry childBody atCopy site.position origin
    (by rw [sourceBytes]; exact fit) dst source (count.trans sourceBytes.symm)
    grant apart link ret (site.decoded layout).2
  obtain ⟨out, trace, done, _, _, countBound, _⟩ := _root_.ARM64.discv5_copy.equal.termination child admitted
  have copyReady : runDecoded site.setup s = site.prepared s := copy_setup_effect s site.reg _
  have prepLive : (runDecoded site.setup s).status = .Running := by rw [copyReady]; exact body.live
  have prepared := fragment_bound (site.decoded layout).1 pc (entry.wrapperPreserved (body.outside entry))
    prepLive (scope := callScope layout initial) (fun _ h => .inl (.inl h))
    (fun e h item present j hj => .inl (free_decoded site.setup s
      (by cases site <;> decide +kernel) e h item present j hj))
  rw [copyReady] at prepared
  have branchFetch : ∀ j < 4,
      (callScope layout initial).protected ((site.prepared s).pc + BitVec.ofNat 64 j) := by
    rw [preparedPC]
    exact entry.wrapperFetch site.call.offset (by cases site <;> decide +kernel)
  have branch := call_bound (layout := layout) site.call preparedPC
    (show (image layout initial.pc).CodeLoaded (site.prepared s).mem from entry.wrapperPreserved (body.outside entry))
    (show (site.prepared s).status = .Running from body.live) branchFetch
  have abi := _root_.ARM64.discv5_copy.equal.abi child out trace admitted done
  have eu := (_root_.ARM64.discv5_copy.equal.reference child out trace admitted done).1
  have safe := (_root_.ARM64.discv5_copy.equal.memorySafety child out trace admitted done).2.1
  have copied := copied_octets admitted done
  obtain ⟨valid, _, owner⟩ := stackWindow entry site.position site.width fit
  have r : site.position + site.width ≤ 192 := by cases site <;> decide +kernel
  have preserved := preserve_body_after_copy childBody admitted done (fun p hit => by
    rw [dst, count] at hit
    exact owner p (Discv5.Hash.ARM64.region_of_within _ valid hit)) (fun p saved hit => by
    rw [dst, count] at hit
    exact payloadDisjointSaved entry site.position site.width r p
      ⟨Discv5.Hash.ARM64.region_of_within _ valid hit, saved⟩)
  have bytesBound : trace.length ≤ 5 * site.width + 4 := by rw [count] at countBound; exact countBound
  have before : BoundedTrace (program initial.pc layout) s (site.prepared s) 2
      (callScope layout initial) := prepared
  have codeGuard (p : BitVec 64) (h : (⟨child.pc, 48⟩ : Region).Contains p) :
      (callScope layout initial).protected p := by
    rw [atCopy] at h
    exact .inl (.inr (.inl h))
  have sourceGuard (p : BitVec 64)
      (h : (⟨Discv5.Copy.ARM64.source child, Discv5.Copy.ARM64.size child⟩ : Region).Contains p) :
      (callScope layout initial).protected p := by
    unfold Discv5.Copy.ARM64.source at h
    rw [source, count, ← sourceBytes] at h
    have hit : (site.source initial).Contains p := by exact h
    cases site with
    | challenge => exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))))
    | ephemeral =>
      have inHeader := regionSlice_inside (callerHeader initial) 160 33 entry.headerGrant.valid
        (by change 160 + 33 ≤ 1064; decide) p hit
      exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inHeader))))))))))
    | destination => exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hit))))))))))
  have destGrant (p : BitVec 64)
      (h : (⟨Discv5.Copy.ARM64.destination child, Discv5.Copy.ARM64.size child⟩ : Region).Contains p) :
      (callScope layout initial).exclusive p := by
    unfold Discv5.Copy.ARM64.destination at h
    rw [dst, count] at h
    obtain ⟨_, inside, _⟩ := stackWindow entry site.position site.width fit
    exact .inl (inside p h)
  have ran := (before.append branch).append
    (copy_bound (base := initial.pc) (layout := layout) admitted done bytesBound codeGuard sourceGuard destGrant)
  have ranBound : BoundedTrace (program initial.pc layout) s out (3 + 5 * site.width + 4)
      (callScope layout initial) := by
    rw [show 3 + 5 * site.width + 4 = (2 + 1) + (5 * site.width + 4) by omega]
    exact ran
  have prepareTrace := fragment_trace (site.decoded layout).1 pc
    (entry.wrapperPreserved (body.outside entry)) prepLive
  rw [copyReady] at prepareTrace
  have branchTrace := call_trace (layout := layout) site.call preparedPC
    (show (image layout initial.pc).CodeLoaded (site.prepared s).mem from
      entry.wrapperPreserved (body.outside entry))
    (show (site.prepared s).status = .Running from body.live)
  have copyTrace := CopyObservation.replay (base := initial.pc) (layout := layout) done.1
    (_root_.ARM64.discv5_copy.equal.effects _ _ _ admitted done).2
  have continuation := abi.1.trans link
  rw [childBody.sp, continuation] at copyTrace
  have physicalTrace : FetchedTrace (program initial.pc layout) s (site.physical layout initial s trace) out := by
    simpa only [PayloadSite.physical, List.append_assoc] using (prepareTrace.append branchTrace).append copyTrace
  refine ⟨out, trace, done, ranBound, preserved, continuation, ?_, ?_, ?_, admitted, physicalTrace⟩
  · change out.readReg64 .x0 = child.readReg64 .x0 + BitVec.ofNat 64 (Discv5.Copy.ARM64.size child) at eu
    rw [dst, count, BitVec.add_assoc, ← BitVec.ofNat_add] at eu
    exact eu
  · change octets out.mem (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) =
      octets child.mem (child.readReg64 .x1) (Discv5.Copy.ARM64.size child) at copied
    rw [dst, source, count] at copied
    refine copied.trans (octets_congr (fun i hi => ?_))
    apply childBody.outside entry
    intro onStack
    exact apart _ ⟨onStack, caller_region_contains_offset origin grant.valid i (sourceBytes.symm ▸ hi)⟩
  · intro p localOnly
    apply safe p
    intro hit
    change Within (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) p at hit
    exact localOnly (by rwa [dst, count] at hit)


private theorem startDomain {layout : LinkLayout} {s t : State} (body : Body s t) :
    Body s (Call.child layout s.pc .domain t) :=
  ⟨body.live, body.sp, body.key, body.header, body.challenge, body.ephemeral,
    body.destination, body.output, body.savedCells, body.exterior, body.permissions, body.readable,
    body.platform.trans (call_platform layout s.pc .domain t)⟩

theorem CallerEntry.domainBody {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    Body s (domainCall layout s) := by
  have opened := open_frame s entry.saveAccess
  have before : Body s (runDecoded entryCode s) := by
    refine ⟨opened.live.trans entry.running, opened.stack, opened.publicKey, opened.header,
      opened.challenge, opened.ephemeral, opened.destination, opened.valid,
      (fun p _ => congrArg (fun m : Memory => m.cells p) opened.memory), ?_, ?_, ?_,
      wrapper_platform s entryCode (by decide +kernel)⟩
    · intro p outside
      rw [opened.memory]
      apply entry.frameOutside
      intro onSaved
      apply outside
      have valid := Crypto.HMACSHA256.stackRegion_valid s.sp 288
        (Nat.le_trans (by decide : 288 ≤ 2144) entry.stackSize)
      have slice : saved s = Crypto.HMACSHA256.regionSlice (localFrame s) 192 96 :=
        (Crypto.HMACSHA256.stackRegion_slice s.sp 288 192 96 (by decide)).symm
      exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid
        (by change 192 + 96 ≤ 288; decide) p (slice ▸ onSaved)
    · intro p
      rw [opened.memory]
      exact Crypto.HMACSHA256.ARM64.writeWords_perm _ _ _ _ _
    · intro p n canRead
      rw [opened.memory]
      exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ canRead
  exact startDomain before

theorem CallerEntry.afterDomain {layout : LinkLayout} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation} (entry : CallerEntry layout s)
    (done : Discv5.Copy.ARM64.Completed (domainCall layout s) t events) : Body s t := by
  obtain ⟨_, _, _, dest, _, count, _, _⟩ := entry.domainRegisters
  obtain ⟨valid, _, owned⟩ := stackWindow entry 0 27 (by decide)
  have same : s.sp - 288#64 + BitVec.ofNat 64 0 = s.sp - 288#64 := BitVec.add_zero _
  apply preserve_body_after_copy entry.domainBody entry.domainEntry done
  · intro p hit
    rw [dest, count, ← same] at hit
    exact owned p (Discv5.Hash.ARM64.region_of_within _ valid hit)
  · intro p saved hit
    rw [dest, count, ← same] at hit
    exact payloadDisjointSaved entry 0 27 (by decide) p
      ⟨Discv5.Hash.ARM64.region_of_within _ valid hit, saved⟩


private theorem preserve_prefix {m n : Memory} {base : BitVec 64} {count length : Nat}
    (fit : count + length ≤ 288)
    (localOnly : ∀ p, ¬ Within (base + BitVec.ofNat 64 count) length p → n.cells p = m.cells p) :
    octets n base count = octets m base count := by
  apply octets_congr
  intro i hi
  apply localOnly
  rintro ⟨j, hj, hit⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hit
  have delta := congrArg (fun p => (p - base).toNat) hit
  change (base + BitVec.ofNat 64 i - base).toNat =
    (base + BitVec.ofNat 64 (count + j) - base).toNat at delta
  simp only [address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show count + j < 2 ^ 64 by omega)] at delta
  omega

structure PayloadExecution (layout : LinkLayout) (s a b c d : State)
    (ta tb tc td : List Discv5.Copy.ARM64.Observation) : Prop where
  domain : Discv5.Copy.ARM64.Completed (domainCall layout s) a ta
  domainResume : a.pc = s.pc + 0x48#64
  cursorA : a.readReg64 .x0 = s.sp - 288#64 + 27#64
  bodyA : Body s a
  challengeEntry : Discv5.Copy.ARM64.Entry (PayloadSite.challenge.child layout s a)
  challenge : Discv5.Copy.ARM64.Completed (PayloadSite.challenge.child layout s a) b tb
  challengeResume : b.pc = s.pc + 0x54#64
  cursorB : b.readReg64 .x0 = s.sp - 288#64 + 90#64
  bodyB : Body s b
  ephemeralEntry : Discv5.Copy.ARM64.Entry (PayloadSite.ephemeral.child layout s b)
  ephemeral : Discv5.Copy.ARM64.Completed (PayloadSite.ephemeral.child layout s b) c tc
  ephemeralResume : c.pc = s.pc + 0x60#64
  cursorC : c.readReg64 .x0 = s.sp - 288#64 + 123#64
  bodyC : Body s c
  destinationEntry : Discv5.Copy.ARM64.Entry (PayloadSite.destination.child layout s c)
  destination : Discv5.Copy.ARM64.Completed (PayloadSite.destination.child layout s c) d td
  path : FetchedTrace (program s.pc layout) s (domainTrace layout s ta ++
    PayloadSite.challenge.physical layout s a tb ++ PayloadSite.ephemeral.physical layout s b tc ++
    PayloadSite.destination.physical layout s c td) d

theorem CallerEntry.copyPayload {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    ∃ t, BoundedTrace (program s.pc layout) s t 818 (callScope layout s) ∧ Body s t ∧ t.pc = s.pc + 0x6c#64 ∧
      octets t.mem (s.sp - 288#64) 155 =
        "discovery v5 identity proof".toUTF8.data.toList ++ octets s.mem (s.readReg64 .x1) 63 ++
          octets s.mem (s.readReg64 .x2 + 160#64) 33 ++ octets s.mem (s.readReg64 .x3) 32 ∧
      ∃ a b c ta tb tc td, PayloadExecution layout s a b c t ta tb tc td := by
  obtain ⟨a, ta, domain, head, pcA, _, cursorA, bytesA, pathA⟩ := entry.domainRun
  have stageA := entry.afterDomain domain
  obtain ⟨b, tb, doneB, ab, stageB, pcB, cursorB, bytesB, frameB, entryB, pathB⟩ :=
    PayloadSite.challenge.run entry stageA pcA cursorA
  obtain ⟨c, tc, doneC, bc, stageC, pcC, cursorC, bytesC, frameC, entryC, pathC⟩ :=
    PayloadSite.ephemeral.run entry stageB pcB cursorB
  obtain ⟨d, td, doneD, cd, stageD, pcD, _, bytesD, frameD, entryD, pathD⟩ :=
    PayloadSite.destination.run entry stageC pcC cursorC
  refine ⟨d, head.append (ab.append (bc.append cd)), stageD, pcD, ?_,
    a, b, c, ta, tb, tc, td, domain, pcA, cursorA, stageA, entryB, doneB, pcB, cursorB, stageB,
    entryC, doneC, pcC, cursorC, stageC, entryD, doneD,
    ((pathA.append pathB).append pathC).append pathD⟩
  have a' : octets a.mem (s.sp - 288#64) 27 = "discovery v5 identity proof".toUTF8.data.toList := bytesA
  have b' : octets b.mem (s.sp - 288#64) (27 + 63) =
      "discovery v5 identity proof".toUTF8.data.toList ++ octets s.mem (s.readReg64 .x1) 63 := by
    rw [octets_append, preserve_prefix (by decide : 27 + 63 ≤ 288) frameB, a']
    exact congrArg (_ ++ ·) bytesB
  have c' : octets c.mem (s.sp - 288#64) (90 + 33) =
      "discovery v5 identity proof".toUTF8.data.toList ++ octets s.mem (s.readReg64 .x1) 63 ++
        octets s.mem (s.readReg64 .x2 + 160#64) 33 := by
    rw [octets_append, preserve_prefix (by decide : 90 + 33 ≤ 288) frameC, b']
    exact congrArg (_ ++ ·) bytesC
  change octets d.mem (s.sp - 288#64) (123 + 32) = _
  rw [octets_append, preserve_prefix (by decide : 123 + 32 ≤ 288) frameD, c']
  exact congrArg (_ ++ ·) bytesD

end Discv5.IDVerify.ARM64
