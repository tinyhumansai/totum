import repository from "virtual:repository"

export const GITHUB = "https://github.com/tinyhumansai/totum"
export const FORUM = `${GITHUB}/discussions`
export const PYPI = "https://pypi.org/project/totum/"
export const DISCORD = "https://discord.tinyhumans.ai/"

/** The address of a page or file of this site. */
export function to(path: string): string {
  return import.meta.env.BASE_URL + path.replace(/^\//, "")
}

export type NavItem = {
  title: string
  href: string
  /** The pages it was split into, which the menu shows while one of them is open. */
  parts?: NavItem[]
}

/** A page of the site, with the parts of the document there, if it was split. */
function page(title: string, path: string): NavItem {
  const parts = repository.documents
    .find((document) => document.path === path)
    ?.parts.map((part) => {
      const document = repository.documents.find((d) => d.path === part)
      return { title: document?.title ?? part, href: to(part) }
    })
  return { title, href: to(path), ...(parts?.length ? { parts } : {}) }
}

export const SECTIONS: { title: string; items: NavItem[] }[] = [
  {
    title: "Start here",
    items: [
      page("Learn Totum", "/learn/"),
      page("Prove things", "/prove/"),
      page("Playground", "/play/"),
      page("Use it with an agent", "/agents/"),
    ],
  },
  {
    title: "Documentation",
    items: [
      page("Language reference", "/reference/"),
      page("Values", "/values/"),
      page("The command", "/command/"),
      page("Shortcuts and ranges", "/ranges/"),
      page("Kinds of reactions", "/mechanisms/"),
      page("Sequences and genomes", "/specs/sequences/"),
      page("Limits of cell models", "/specs/cell-model-limits/"),
      page("Worlds", "/specs/worlds/"),
      page("Records of a search", "/records/"),
      page("Library", "/library/"),
      page("Law derivations", "/derivations/"),
      page("Experiments", "/experiments/"),
    ],
  },
  {
    title: "Proofs",
    items: [
      page("Proofs for every case", "/every-case/"),
      page("What to trust", "/specs/every-case-trust/"),
      page("Taking cases", "/cases/"),
      page("For each n", "/specs/each-n/"),
      page("Unfinished proofs", "/unfinished/"),
      page("Proofs that others can check", "/certificates/"),
      page("Sums with a bound", "/specs/series/"),
      page("Mean values and Taylor bounds", "/specs/intervals/"),
      page("Definite integrals", "/specs/integrals/"),
      page("Powers and logs", "/specs/exp-log/"),
      page("Least and greatest", "/specs/finite-sets/"),
      page("Vectors and matrices", "/specs/vectors/"),
      page("The angle of a point", "/specs/angle-lift/"),
      page("Paths that cannot close", "/specs/closed-orbits/"),
      page("Finding what lasts", "/discovery/"),
      page("Following motions", "/orbits/"),
      page("Matrix exponentials and linear motions", "/specs/linear-motions/"),
      page("One motion in boxes", "/specs/flows/"),
      page("Going round", "/specs/rounds/"),
      page("First hits", "/specs/first-hits/"),
      page("How motions drift apart", "/specs/growth/"),
    ],
  },
  {
    title: "Why it is this way",
    items: [
      page("Executable science", "/research/narrative/"),
      page("Research", "/research/"),
      page("Decisions", "/decisions/"),
    ],
  },
  {
    title: "Community",
    items: [
      { title: "Forum", href: FORUM },
      { title: "Discord", href: DISCORD },
      { title: "GitHub", href: GITHUB },
      page("Get involved", "/community/"),
      page("Contributing", "/contributing/"),
      page("Roadmap", "/roadmap/"),
    ],
  },
]

/**
 * How a link opens. One that leaves the site, such as to GitHub or Discord, opens in a new tab, so
 * that the page it came from stays open. The site's own links are relative, so none of them do.
 */
export function opening(href: string): {
  target?: "_blank"
  rel?: string
} {
  return /^https?:\/\//.test(href)
    ? { target: "_blank", rel: "noreferrer" }
    : {}
}

/** The page for a file of the repository, or where GitHub shows it. */
export function addressOf(file: string): string {
  const document = repository.documents.find((d) => d.file === file)
  if (document) return to(document.path)
  if (file === "docs/specs/world.md") return to("/library/")
  if (file === "docs/adr") return to("/decisions/")
  const program = /^(src\/lib|examples).*\/(\w+)\.totum\.py$/.exec(file)
  if (program) {
    const [, folder, name] = program
    if (folder === "src/lib") return to(`/library/${name}/`)
    if (file.startsWith("examples/experiments/"))
      return to(`/experiments/${name}/`)
    return to(`/play/?program=${name}`)
  }
  return `${GITHUB}/blob/main/${file}`
}

/** Where a link written in a document of the repository leads. */
export function resolveLink(href: string, from: string): string {
  const blob = `${GITHUB}/blob/main/`
  if (href.startsWith("#")) return href
  if (/^[a-z]+:/.test(href) && !href.startsWith(blob)) return href
  const base = new URL(href.startsWith(blob) ? "/" : `/${from}`, "file://")
  const target = new URL(
    href.startsWith(blob) ? href.slice(blob.length) : href,
    base
  )
  return (
    addressOf(decodeURI(target.pathname).replace(/^\/|\/$/g, "")) + target.hash
  )
}
